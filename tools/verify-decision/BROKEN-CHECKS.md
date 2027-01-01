# The verifier with a rule missing

A list of passing tests does not show what they would miss. So for each release of `brainchain-verify`, one rule at a time is taken out of a copy of it, and its tests run against that copy. A rule is caught when a test then fails.

Version 0.20.1: 38 of 38 missing rules caught.

## A task's grade

| Rule taken out | Result | First test to fail |
| --- | --- | --- |
| The record's bytes hash to the payloadHash on chain | Caught | the withheld header: is refused on a hire or a change, which carry no work |
| The request to the judges hashes to the inputHash on chain | Caught | the withheld header: is refused where the chain shows the work is public |
| The Recorded event states the same decision as the log's storage | Caught | a record that breaks one rule: fails when the Recorded event and the log's storage state different decisions |
| The record is of the kind of decision the chain recorded | Caught | a record that breaks one rule: fails when the record is of another kind than the chain recorded |
| The task the record names is the decision's subject on chain | Caught | records the Lean check decided: fails the verdict when the chain records the decision under another subject: a Lean task's, or another grade's |
| The probabilities cover exactly the options asked about | Caught | a record that breaks one rule: fails when the probabilities leave out an option or add one |
| The record's answer is the one on chain | Caught | the withheld header: still catches every change the chain can see on a copy it honours |
| The record's confidence is the one on chain | Caught | the withheld header: still catches every change the chain can see on a copy it honours |
| The brief's bytes hash to the briefHash on chain | Caught | briefs: fail when the bytes do not match the hash on chain |
| The question quotes the task's brief | Caught | the withheld header: still catches every change the chain can see on a copy it honours |
| The levels scored against are the brief's | Caught | a record that breaks one rule: fails when the grade was scored against levels other than the brief's |
| The second grader's probability of paying follows from its own probabilities | Caught | a record that breaks one rule: fails when either grader's stated probability of paying is not the one its own probabilities give |
| Jev's probability of paying follows from its own probabilities | Caught | a record that breaks one rule: fails when either grader's stated probability of paying is not the one its own probabilities give |
| The lower of the two graders' probabilities decides | Caught | a record that breaks one rule: fails when either grader's stated probability of paying is not the one its own probabilities give |
| The confidence follows from the graders' probabilities | Caught | a panel of judges: holds three judges to the lowest when the third is lowest, which the two-grader rule cannot see |
| The answer follows from the graders' probabilities | Caught | a panel of judges: pays once the weighted probability reaches the bar, rounded to four decimals as median is |
| A brief's checks were run | Caught | a run of the brief's checks: is owed by a task's record whose brief carries checks |
| Work whose checks failed is rejected at 100% | Caught | a run of the brief's checks: fails under any other answer when it did not pass |
| Work is accepted only from the task's grade threshold | Caught | a record that breaks one rule: fails when the board did not do what the grade and the task's threshold call for |
| The board did what the grade and threshold call for | Caught | a record that breaks one rule: fails when the board did not do what the grade and the task's threshold call for |

## A ruling on a dispute or an appeal

| Rule taken out | Result | First test to fail |
| --- | --- | --- |
| The levels the judges were shown are the brief's | Caught | a ruling that breaks one rule: fails when the levels shown, or the ones shown as paid, are not the brief's |
| The levels shown as paid are the ones the brief pays | Caught | a ruling that breaks one rule: fails when the levels shown, or the ones shown as paid, are not the brief's |
| A ruling by Jev alone gives the answer Jev finds most likely | Caught | a ruling that breaks one rule: fails when Jev ruled alone and the answer is not its most likely option |
| The confidence of a ruling by Jev alone is the probability of its answer | Caught | a ruling that breaks one rule: fails when Jev ruled alone and the confidence is not its probability of the answer |
| A ruling by several judges follows from the probability each puts on paying | Caught | a panel of judges: rules under the panel's rule as a grade is decided |
| A ruling counts only from the task's ruling threshold | Caught | a ruling that breaks one rule: fails on a dispute when the board applied a ruling below the task's threshold, or kept the earlier decision against one that reached it |
| The board applied the ruling, or kept the grade, as the threshold calls for | Caught | a ruling that breaks one rule: fails on a dispute when the board applied a ruling below the task's threshold, or kept the earlier decision against one that reached it |
| The board paid or refunded as the ruling says | Caught | a ruling that breaks one rule: fails on a dispute when the board paid against the ruling, or refunded against it |
| On appeal, the board applied the ruling, or kept the one before it, as the threshold calls for | Caught | a ruling that breaks one rule: fails on appeal when the board applied a ruling below the task's threshold, or kept the earlier decision against one that reached it |
| On appeal, the board paid or refunded as the ruling says | Caught | a ruling that breaks one rule: fails on appeal when the board paid against the ruling, or refunded against it |

## A panel of judges, on a grade or a ruling

| Rule taken out | Result | First test to fail |
| --- | --- | --- |
| Each judge's probability of paying follows from its own probabilities | Caught | a panel of judges: fails a rule that is not a candidate, a judge whose own probabilities disagree, and a bar below the brain's |
| Each judge's probabilities cover exactly the options asked about | Caught | a panel of judges: fails a judge whose probabilities leave out an option or add one |
| Jev's probability of paying follows from its own probabilities | Caught | a panel of judges: fails when Jev's stated probability of paying is not the one its own probabilities give |
| A panel never decides on one judge alone | Caught | a panel of judges: divides a short panel's weights over the members that answered, at the higher bar, and decides on two answers or none |
| The value of each way to combine the judges follows from their probabilities | Caught | a panel of judges: fails a candidate's value that the judges' probabilities do not give |
| The record gives a value for every way it could have combined them | Caught | a panel of judges: fails a candidate's value that the judges' probabilities do not give |
| A panel short of a judge pays only from the higher bar | Caught | a panel of judges: pays a panel without the second grader only at the higher bar, and names the one it decided without |
| The higher bar is the one BrainChain sets | Caught | a panel of judges: fails a rule that is not a candidate, a judge whose own probabilities disagree, and a bar below the brain's |

These are rules the verdicts on a task's grade and on a ruling rest on. Most of the first table holds for a ruling too. The list does not cover every check the tool makes: receipts, attestations and agent records have tests of their own that are not tried this way yet. A caught rule shows that a test notices when the whole rule is gone, not that every smaller fault in it would be noticed. Rules the tests missed when first tried are named in the [changelog](CHANGELOG.md), with the tests added for them.

To run it: `npm ci && npm run broken-checks`. The rules and the text taken out for each are in [scripts/broken-checks.mjs](scripts/broken-checks.mjs).
