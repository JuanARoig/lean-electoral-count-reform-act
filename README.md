# Electoral Count Reform Act in Lean 4

[![Verify](https://github.com/JuanARoig/lean-electoral-count-reform-act/actions/workflows/ci.yml/badge.svg)](https://github.com/JuanARoig/lean-electoral-count-reform-act/actions/workflows/ci.yml)
[![Lean 4.37.1](https://img.shields.io/badge/Lean-4.37.1-315c83)](lean-toolchain)
[![MITNC-1.0](https://img.shields.io/badge/license-MITNC--1.0-86432c)](LICENSE)

**Can a candidate win with 269 electoral votes?** Consider 538 seats. Two candidates
have 269 and 268 undisputed presidential votes. Both houses of Congress sustain
a valid objection affecting the remaining seat. The ground for that objection
changes the answer.

| One disputed seat | Counted presidential votes | Electors in the majority calculation | Votes needed | Outcome |
| --- | ---: | ---: | ---: | --- |
| Elector was unlawfully certified | 269–268 | 537 | 269 | A has a majority |
| Presidential vote was irregular | 269–268 | 538 | 270 | No electoral majority |

[3 U.S.C. § 15(e)(2)](https://uscode.house.gov/us/usc/119-124/t3/s15/)
adjusts the number of electors used to compute a majority for failed appointments
and sustained certification objections. An objection to how a vote was given
can exclude that vote while leaving the elector in the majority calculation.

Lean proves the example in [`pivotal_269`](ECRA.lean). The more general
[`grounds_change_result_iff`](Count.lean) gives the exact condition for any
candidate and any number of other seats. If the other seats contribute
$n$ appointed electors and the candidate receives $v$ votes, the distinction
changes that candidate's majority status exactly when $2v = n + 1$.

## Run the model

Install [Lean via elan](https://lean-lang.org/install/). The project pins Lean
4.37.1 and has no external package dependencies.

```sh
git clone https://github.com/JuanARoig/lean-electoral-count-reform-act.git
cd lean-electoral-count-reform-act
lake build
lake exe ecra compare 269 268
```

| Command after `lake exe ecra` | What to look for |
| --- | --- |
| `compare 269 268` | Add one disputed seat and compare the two grounds. |
| `signatures 100 435` | 20 Senate signatures and 87 House signatures for the supplied membership. |
| `signatures 99 430` | The minima become 20 and 86. Each chamber rounds up independently. |
| `calendar 2024` | November 5 election, December 11 certification deadline, December 17 meeting, December 25 recovery check and January 6 joint session. |
| `replay 2024` | Check both office totals across all 50 states and D.C. |

The signature inputs are members duly chosen and sworn. The calendar projects
the ordinary statutory schedule and leaves exceptional voting periods to the
state-specific rules. The comparison demo accepts up to 10,000 undisputed votes.
The proofs have no such limit.

## What Lean proves

The four proof modules contain **71 named theorems** about a model of
[Title I of Division P of Public Law 117-328](https://www.govinfo.gov/content/pkg/PLAW-117publ328/html/PLAW-117publ328.htm),
136 Stat. 5233–5241. The [statutory crosswalk](STATUTE.md) connects each
section to the corresponding definitions, assumptions and limits.

| Module | Selected guarantees |
| --- | --- |
| [Procedure.lean](Procedure.lean) | Calendar bounds, certificate timing, priority of qualifying judicial relief, six distribution roles and missing-certificate recovery |
| [Count.lean](Count.lean) | Exact one-fifth threshold, concurrence on the same filing, adjusted majority, uniqueness and invariance under reordering resolved seats |
| [Session.lean](Session.lean) | Alphabetical processing, no unilateral ruling, no joint debate, separate debate limits and no dissolution before declaration |
| [ECRA.lean](ECRA.lean) | Certificate and vacancy checks, accounting for every entitled seat, rejection of incomplete records and the 269-vote example |

### Three different outcomes

The top-level function `auditCount` checks a supplied roster, state files and a
record of the joint session. The types distinguish an incomplete audit from a
completed count with no electoral majority.

- **Review required** means `auditCount` returned `none`. An unresolved seat,
  conflicting evidence for an occupied seat or a prohibited action can cause this.
- **No electoral majority** means the audit returned an outcome and the office's
  winner field is `none`. The model stops before the contingent election.
- **Electoral majority** means the winner field contains a candidate ID. The
  proof of `winner_iff` shows this happens exactly when that candidate's tally
  exceeds half of the adjusted number of electors.

The legal status of an elector, the merits of a challenge, and the votes of
the two houses require evidence. The model takes these facts as inputs. It
cannot authenticate certificates, decide lawsuits or certify an election.

## Replay and verification

[Replay.lean](Replay.lean) records the four candidate totals for each jurisdiction
from the [National Archives' 2024 results](https://www.archives.gov/electoral-college/2024).
It preserves the split votes in Maine and Nebraska. The test reconstructs
538 seats and checks Harris 226, Trump 312, Walz 226 and Vance 312. The pairing
of individual ballots, administrative records and uncontested session are
synthetic fixtures. The replay checks the arithmetic against published data.

```sh
lake test
bash verify.sh
```

[Tests.lean](Tests.lean) checks 190,641 signature cases, 512 filing combinations
and 1,076 two-candidate counts. It also tests the procedural rules and the
national replay. [verify.sh](verify.sh) runs the Linux checks used by GitHub
Actions, including the CLI, both Lean kernel replay tools and three additional
checkers for the exported proofs, Con-Ron, Con-Leche and Nanoda.
[Audit.lean](Audit.lean) permits only `propext`, `Classical.choice` and
`Quot.sound` as axiom dependencies. A proof placeholder fails the audit.

## License

Copyright © 2026 Juan Andres Roig. The original project material uses the
[MIT + NO CLAUDE License (MITNC-1.0)](LICENSE), a source-available license with
an exclusion for Anthropic and related parties. See the
[original template](https://github.com/the-shop/mitnc). The cited legal texts
and official results remain attributable to their respective sources.
