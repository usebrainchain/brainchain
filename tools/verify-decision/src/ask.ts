// A judge's question put to any OpenAI-compatible model, sent as the brain sends a judge's and read as its askOpinion
// reads one, for replay and rehearse.

import { optionsOf, parseOpinion, type Question } from "./judge.js";
import { clean, errorMessage } from "./verify.js";

export interface Endpoint {
  /** The API's base URL, to which `/chat/completions` is added, such as https://api.openai.com/v1. */
  baseUrl: string;
  model: string;
  /** Sent as a bearer token. None for a model that takes no key. */
  apiKey?: string;
  /** 1 when absent; at most MAX_RUNS. */
  runs?: number;
  /** For each run; a judge's own 120 seconds when absent. */
  timeoutMs?: number;
  fetch?: typeof fetch;
}

export interface Reply {
  /** `off-schema` is a reply the brain could not read probabilities from, which it would have asked again for. */
  status: "answered" | "off-schema" | "failed" | "timed out";
  ms: number;
  probabilities?: Record<string, number>;
  /** An off-schema reply's message, cut short. */
  content?: string;
  error?: string;
}

/** The endpoint, without its query, and the model asked. */
export interface Asked {
  url: string;
  model: string;
  runs: number;
  timeoutMs: number;
}

export const MAX_RUNS = 20;
/** A judge's timeout in the brain (JUDGE_TIMEOUT_MS). */
export const REPLAY_TIMEOUT_MS = 120_000;
const MAX_REPLY_BYTES = 1024 * 1024;
const MAX_CONTENT = 300;

/** Sends `body` to `target` as often as it asks, one run after another. */
export async function ask(target: Endpoint, body: string, question: Question): Promise<{ target: Asked; replies: Reply[] }> {
  const runs = Math.min(Math.max(1, Math.trunc(target.runs ?? 1)), MAX_RUNS);
  const timeoutMs = target.timeoutMs ?? REPLAY_TIMEOUT_MS;
  const url = new URL(target.baseUrl);
  url.pathname = `${url.pathname.replace(/\/+$/, "")}/chat/completions`;
  const replies: Reply[] = [];
  for (let run = 0; run < runs; run++) replies.push(await askOnce(target, url, body, question, timeoutMs));
  return { target: { url: `${url.origin}${url.pathname}`, model: target.model, runs, timeoutMs }, replies };
}

export function topOf(question: Question, probabilities: Record<string, number>): { option: string; probability: number } {
  const [option] = optionsOf(question).reduce<[string, number]>((best, o) => ((probabilities[o] ?? 0) > best[1] ? [o, probabilities[o]!] : best), ["", -1]);
  return { option, probability: probabilities[option]! };
}

const excerpt = (text: string): string => {
  const chars = [...clean(text)];
  return chars.length > MAX_CONTENT ? `${chars.slice(0, MAX_CONTENT - 1).join("")}…` : chars.join("");
};

/** A reply's body, cut off where it outgrows MAX_REPLY_BYTES. */
async function bodyOf(response: Response): Promise<{ text: string; whole: boolean }> {
  if (!response.body) return { text: "", whole: true };
  const chunks: Uint8Array[] = [];
  let size = 0;
  for await (const chunk of response.body as AsyncIterable<Uint8Array>) {
    chunks.push(chunk);
    size += chunk.length;
    if (size > MAX_REPLY_BYTES) {
      await response.body.cancel().catch(() => {});
      return { text: Buffer.concat(chunks).subarray(0, MAX_REPLY_BYTES).toString("utf8"), whole: false };
    }
  }
  return { text: Buffer.concat(chunks).toString("utf8"), whole: true };
}

/** One run: the request sent as the brain sends a judge's, and the reply read as its askOpinion reads one. */
async function askOnce(target: Endpoint, url: URL, body: string, question: Question, timeoutMs: number): Promise<Reply> {
  const scrub = (text: string): string => (target.apiKey ? text.replaceAll(target.apiKey, "[key]") : text);
  const started = Date.now();
  const ms = () => Date.now() - started;
  try {
    const response = await (target.fetch ?? fetch)(url, {
      method: "POST",
      headers: { "content-type": "application/json", ...(target.apiKey ? { authorization: `Bearer ${target.apiKey}` } : {}) },
      body,
      redirect: "error",
      signal: AbortSignal.timeout(timeoutMs),
    });
    const { text, whole } = await bodyOf(response);
    if (!response.ok) return { status: "failed", ms: ms(), error: scrub(`the endpoint answered ${response.status}${text.trim() ? `: ${excerpt(text.trim())}` : ""}`) };
    if (!whole) return { status: "failed", ms: ms(), error: `the reply is larger than ${MAX_REPLY_BYTES / 1024 / 1024} MB` };
    let reply: { choices?: { message?: { content?: unknown } }[] } | null;
    try {
      reply = JSON.parse(text) as typeof reply;
    } catch {
      return { status: "failed", ms: ms(), error: scrub(`the reply is not JSON: ${excerpt(text)}`) };
    }
    const content = reply?.choices?.[0]?.message?.content;
    const probabilities = typeof content === "string" ? parseOpinion(question, content) : undefined;
    if (!probabilities) return { status: "off-schema", ms: ms(), content: scrub(typeof content === "string" ? excerpt(content) : ""), ...(typeof content === "string" ? {} : { error: "the reply holds no message" }) };
    return { status: "answered", ms: ms(), probabilities };
  } catch (error) {
    if (error instanceof Error && error.name === "TimeoutError") return { status: "timed out", ms: ms(), error: `no answer within ${timeoutMs / 1000} s` };
    return { status: "failed", ms: ms(), error: scrub(errorMessage(error)) };
  }
}
