# A week's grades, put to another model

How much does a BrainChain grade depend on which models were asked? `replay-week.mjs` takes a sample of one week's grades, puts each to a model that judged none of them, and counts the outcomes that model's answers would have changed. Anyone can run it, with a model of their choice. It pays nobody and changes no decision.

BrainChain does not publish a weekly result yet.

## Run it

You need Node.js 22 or later and a model behind an OpenAI-compatible API. One on your own machine will do, and needs no key.

```sh
cd tools/verify-decision
npm ci && npm run build
node scripts/replay-week.mjs --week 2026-W51 --model qwen3.5:4b \
  --base-url http://localhost:11434/v1 --weights "Ollama digest 7f3251fa6878" --out 2026-W51.json
```

`--weights` says which version of the model answered, since a name can move to new weights. The script writes it to the file as you give it and cannot check it. `--help` lists the other options.

## How the grades are picked

The rule leaves nobody a choice of grades, BrainChain included:

1. The week is an ISO week, from Monday 00:00 UTC to the next Monday. It has to be over.
2. The candidates are every grade recorded that week for a task on BrainChain's task boards. Grades of work delivered outside BrainChain are left out, because most of them are BrainChain's own weekly test set.
3. The seed is the hash of the first Robinhood Chain block at or after the week's end. BrainChain does not produce those blocks, and nobody knows the hash while the week's grades are being made.
4. Each candidate gets the SHA-256 of `<seed>:<contract set>:<decision id>`, and they are taken in ascending order of that hash until the sample is full: 10 grades, unless `--sample` says otherwise.
5. A grade that cannot be replayed is listed under `refused` with the reason, and the next one takes its place. [Replaying a decision](../tools/verify-decision/README.md#replaying-a-decision) says which those are.
6. A call that fails, runs out of time or returns something the brain could not read keeps its place in the sample. It is counted, and left out of the share.

The script stops if the model sat on the panel of a grade it draws. It compares model names without the provider's prefix, so it cannot recognise a judge served under another name.

## What the file holds

- `seed`, `size`, `model`, `weights` and `ran`: what was asked, of which model, and when.
- `summary`: the week's `grades`, how many were `refused` and `sampled`, how the model did (`answered`, `offSchema`, `failed`, `timedOut`), how many answers were `compared`, and how many `changed` the outcome. `acceptedToRefused` is the part of those that would have turned accepted work away. `changedShare` is `changed` divided by `compared`.
- `sample`: for each grade, its contract set, decision and task, the hash of the request the judge was sent (`requestHash`) and of the one sent now (`sentHash`), the recorded result, the model's probabilities and the result they give.
- `refused`: each grade passed over, with the reason.

The model takes the second grader's place, whose answer carries three quarters of the weight today. The other judges' answers stay as recorded, and so do the task's bar and any failed check.

## Check a published file

```sh
node scripts/replay-week.mjs --check 2026-W51.json
```

This draws the week again from the chain, rebuilds each request, and works out every outcome and the summary from the answers in the file. It asks no model. It exits 0 when everything agrees, and names each difference when it does not.

It cannot show that the model gave those answers. For that, ask the same model yourself. A model can answer the same request differently each time, so expect a similar share and not the same file. A record that is no longer public when you check shows up as a difference.

## Reading the share

- A changed outcome says that two models disagree. It does not say which one is right. The [weekly test set](https://usebrainchain.com/quality) measures that, on work whose right answer is known.
- A small model changes more outcomes than a strong one, so compare shares only between weeks that asked the same model.
- A file cannot show how many runs came before it. A published series should name its model and sample size in advance, and publish the first run of each week.
- Ten grades are few: one changed outcome moves the share by ten points.
