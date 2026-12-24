// The brain's candidate rules and the bar of a panel short of a member (judges.ts). Every panel record values the
// first three; weighted needs the weights a record carries, so only a record with weights values it.
export const BASE_RULES = ["lower-of", "majority", "median"] as const;
export const PANEL_RULES = [...BASE_RULES, "weighted"] as const;
export type PanelRule = (typeof PANEL_RULES)[number];
export const isRule = (rule: string): rule is PanelRule => (PANEL_RULES as readonly string[]).includes(rule);
export const DEGRADED_BAR = 0.9;

/** Each candidate's probability of paying over the members that answered, as the brain's panelRules works it out. */
export function panelRules(paid: number[]): Record<(typeof BASE_RULES)[number], number> {
  const sure = [...paid].sort((a, b) => b - a);
  const n = sure.length;
  const median = n % 2 === 1 ? sure[(n - 1) / 2]! : (sure[n / 2 - 1]! + sure[n / 2]!) / 2;
  return { "lower-of": sure[n - 1]!, majority: sure[Math.floor(n / 2)]!, median: Number(median.toFixed(4)) };
}

/**
 * The weighted rule (judges.ts): each member's weight times its probability of
 * paying, in panel order, rounded as median is. Short of a member, each
 * answering weight is divided by their sum, so the panel decides at the higher
 * bar as under any other rule. Answering weights that sum to 0 give no value:
 * the brain then waits rather than decide.
 */
export function weightedRule(weights: readonly number[], paid: readonly (number | undefined)[]): number | undefined {
  const answered = paid.flatMap((p, i) => (p === undefined ? [] : [[weights[i]!, p] as const]));
  const scale = answered.length < paid.length ? answered.reduce((sum, [w]) => sum + w, 0) : 1;
  if (scale === 0) return undefined;
  return Number(answered.reduce((sum, [w, p]) => sum + (w / scale) * p, 0).toFixed(4));
}

/** Why `weights` cannot be a panel's of `size` members, or undefined when they can. */
export function weightsWrong(weights: unknown, size: number): string | undefined {
  if (!Array.isArray(weights) || !weights.every((w) => typeof w === "number")) return "the record's weights are not a list of numbers";
  if (weights.length !== size) return `the record carries ${weights.length} weight${weights.length === 1 ? "" : "s"} for a panel of ${size} members`;
  const outside = weights.find((w) => w < 0 || w > 1);
  if (outside !== undefined) return `the weight ${outside} is not between 0 and 1`;
  // To four decimals, as the brain checks them, so a third written out as 0.3333 does not count as one.
  const sum = Number(weights.reduce((total, w) => total + w, 0).toFixed(4));
  return sum === 1 ? undefined : `the weights sum to ${sum}, not 1`;
}

/** Every merge of two lists that keeps each list's own order. */
export function merges<T>(a: readonly T[], b: readonly T[]): T[][] {
  if (a.length === 0 || b.length === 0) return [[...a, ...b]];
  return [...merges(a.slice(1), b).map((rest) => [a[0]!, ...rest]), ...merges(a, b.slice(1)).map((rest) => [b[0]!, ...rest])];
}
