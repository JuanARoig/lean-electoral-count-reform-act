# Statutory crosswalk and model assumptions

The subject is the **Electoral Count Reform Act of 2022**, Division P, Title I,
§§ 101–111 of [Public Law 117-328](https://www.govinfo.gov/content/pkg/PLAW-117publ328/html/PLAW-117publ328.htm)
(December 29, 2022), 136 Stat. 5233–5241. The section numbers in the middle
column refer to [Title 3, Chapter 1 of the U.S. Code](https://www.govinfo.gov/content/pkg/USCODE-2024-title3/html/USCODE-2024-title3-chap1.htm).
Division P, Title II addresses presidential transitions and is outside this model.

Lean verifies consequences of the definitions below. Interpreting the legal
text and establishing the input facts remain human responsibilities. This is
an educational model and does not provide legal advice.

## From appointment to delivery

| Act | Code | Implementation and boundary |
| --- | --- | --- |
| § 101 | Short title | Identifies the enactment. No decision procedure is needed. |
| § 102 | §§ 1, 2, 21(1) | `electionDay` computes the Tuesday following November's first Monday. `appointmentTiming` checks prior law. `qualifies` requires popular appointment, state modification, extraordinary and catastrophic force majeure, necessity and prior authority. Former § 2 supplies no fallback. |
| § 103 | § 4 | `vacancyAuthorized` requires a vacancy at the meeting and lawful filling under pre-election law. |
| § 104 | §§ 5, 9, 21(2)–(3) | `executive` defaults to the governor or D.C. mayor, subject to a qualifying override. `issuedUnderA1`, `properForm` and `executiveDelivery` separate issuance, content and transmission. `controllingCertificate` applies judicial priority. `panelAndVenue`, `expeditedApplies`, `directReview` and `remandTarget` describe the special federal procedure. |
| § 105 | § 6 | `archive` checks retention for the required year, public-record status and access. |
| § 106 | §§ 7, 10 | `meetingDay` and `meetingComplies` check the first Tuesday after December's second Wednesday, in-state location and prior law. `validPacket` checks sealing and the annex. |
| § 107 | §§ 9–11 | `sentCorrectly` requires six signed packets, separate lists for both offices, the annex, sealing, certification, immediate simultaneous dispatch and the fastest available method. `route` assigns one packet to the Senate president, two to the state officer, two to the Archivist and one to the district judge. Each pair has a reserve and a public copy. |
| § 108 | §§ 12–14 | On December's fourth Wednesday, `recovery` checks the two named recipients and the seat of government separately. `recoveryDuties` checks the state request and the special messenger to the judge. The Archivist substitutes when the Senate president is absent. The repealed messenger penalty has no transition. |

The [procedure module](Procedure.lean) exposes separate compliance checks.
A breach does not automatically invalidate votes. In particular, the executive's
issuance test under [§ 5(a)(1)](https://uscode.house.gov/us/usc/119-124/t3/s5/)
is separate from the seal and security-feature checks in § 5(a)(2).

The model counts dates relative to the electors' meeting for certificates and
relief. Day −6 is timely for ordinary issuance. Day −1 is timely for judicial
relief. Day 0 misses that judicial cutoff. The order's grant date controls.
Only operative orders requiring issuance or revision enter the list. The caller
identifies superseded orders, supplies the correct certificate IDs and verifies
compliance with conclusive federal rulings. The model declines to rank conflicting
operative targets. Judicial procedure assumes a preexisting cause of action,
with the case and panel facts supplied externally. The remand date is a target
for expedition, never a new invalidation rule.

## Joint session and count

| Act | Code | Implementation and boundary |
| --- | --- | --- |
| § 109 | § 15(a)–(c) | `opensCorrectly` checks the ordinary January 6 opening at 1 p.m., House chamber, presiding officer and two tellers per house. A unilateral `chairRuling` invalidates a trace. |
| § 109 | § 15(d) | `beginSession` alphabetizes the jurisdiction batches. `step` checks opening, reading, the call for objections, withdrawal, voting, reconvening and announcement. `inOrder` and `sustained` distinguish signatures, grounds and affirmative concurrence. |
| § 109 | § 15(e) | `resolve` checks an occupied seat against its certificate. `base` counts each remaining appointment once. `tally` and `winner` evaluate each office independently. `declareAndRecord` represents the tellers' list, delivery, announcement and journal entries. |
| § 110 | §§ 16–18 | `debate` checks a single state-wide budget per house, at most five minutes per speaker, one speech per member and up to 60 minutes per side. `recess` checks the question, separate direction, next-day limit with the Sunday exception and fifth-day bar. `step` bars joint debate and premature dissolution. |
| § 111 | § 22 | `remaining` preserves applicability outside a supplied holding. The key can identify an entire rule or one application. An external legal determination sets the scope. |

### How objections work

Under [§ 15(d)](https://uscode.house.gov/us/usc/119-124/t3/s15/) an objection
or other question must be written and have enough signatures in each house.
The inputs give verified distinct signatures from duly chosen and sworn members.
The calculation uses the ceiling of one fifth in each chamber. Impossible
counts above the membership are rejected. An objection also needs a clear,
concise statement without argument on a permitted ground. A procedural question
can require consideration but cannot itself remove an elector or a vote.

The input records whether each house sustained **that particular filing**.
The model never combines a Senate decision on one filing with a House decision
on another. It does not infer an affirmative vote from signature counts. It
assumes the caller has determined quorum, the validity of chamber proceedings,
the relevant state law, the meaning of regularity and the affected seats.

The [session model](Session.lean) batches the papers and all permitted questions
for one jurisdiction. Each event stands for the completed duty. The trace checks
ordering and debate budgets. It assumes the truth of recorded events, immediate
reconvening, appropriate floor control and a separate vote on every matter.
It abstracts from seating arrangements and the detailed parliamentary record.
The recess, archive, calendar, court and packet checks are independent predicates
available to callers. They are not mandatory conditions of `auditCount`.

### What counts toward a majority

[Count.lean](Count.lean) uses one slot per elector in a supplied lawful entitlement.
The [integrated audit](ECRA.lean) checks the ordered input manifest and seat
counts against an external roster. Jurisdiction names must be unique. The caller
supplies the complete roster, a unique mapping of seats to electors, candidate
IDs, the facts supporting a vacancy and the correct scope of each challenge.

| Resolved seat | Contribution to the majority base | Candidate votes |
| --- | ---: | --- |
| Established failure to appoint | 0 | Neither office |
| Appointment removed on sustained certification grounds | 0 | Neither office |
| Appointment retained, presidential vote rejected | 1 | Vice-presidential vote may still count |
| Appointment retained, vice-presidential vote rejected | 1 | Presidential vote may still count |
| Appointment retained, both votes absent or rejected | 1 | Neither office |
| Appointment retained with two accepted votes | 1 | One vote in each office |

An unknown record stops the audit. It cannot silently lower the majority
threshold. A certification objection must be attached to every affected
appointment. Regularity objections are attached only to affected ballots.
A supplied ballot from a qualifying elector counts unless an applicable
objection is sustained. The code makes no independent merits determination.
Section 15(e)(1)(A) explicitly includes lawful vacancy replacements. Because
§ 15(e)(1)(B) specifies § 5 appointments, the model sends a § 4-only replacement
with a sustained challenge for review.

The [Twelfth Amendment](https://www.archives.gov/founding-docs/amendments-11-27)
uses a majority of appointed electors for each office. The threshold is
`floor(base / 2) + 1`. The model assumes eligible candidates. It ends at
an electoral majority or its absence and does not conduct a contingent election.

## Reproducing the historical example

[Replay.lean](Replay.lean) stores all 51 rows in the order published by the
[National Archives](https://www.archives.gov/electoral-college/2024). It
replaces dashes with zeros. The columns are entitlement, Harris, Trump, Walz
and Vance. The code verifies both per-state sums before constructing mock
records. This exercise tests the tallies and procedure on supplied facts.
It makes no finding about any particular elector, court case or filing.
