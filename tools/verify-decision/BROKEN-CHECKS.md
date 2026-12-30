# The verifier with a rule missing

A list of passing tests does not show what they would miss. So for each release of `brainchain-verify`, one rule at a time is taken out of a copy of it, and its tests run against that copy. A rule is caught when a test then fails.

Version 0.20.1: 20 of 20 missing rules caught.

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

These are rules the verdict on a task's grade rests on. The list does not cover every check the tool makes: rulings, receipts, attestations and agent records have tests of their own that are not tried this way yet. A caught rule shows that a test notices when the whole rule is gone, not that every smaller fault in it would be noticed. Rules the tests missed when first tried are named in the [changelog](CHANGELOG.md), with the tests added for them.

To run it: `npm ci && npm run broken-checks`. The rules and the text taken out for each are in [scripts/broken-checks.mjs](scripts/broken-checks.mjs).
