import Init

/-!
# Calendar, appointment and custody
Sections 102–108 of Title I, including 3 U.S.C. §§ 1, 4–7, 9–13, 21.
A compliance check reports a duty. It does not create a remedy for breach.
-/
namespace ECRA

/-- Weekdays are Monday = 0 through Sunday = 6. The caller supplies the
election year. January 1 of Gregorian year 1 was a Monday. November includes
the current year's leap day in the cumulative leap-day count. -/
def novemberFirst (year : Nat) : Nat :=
  (year + 303 + year / 4 + year / 400 - year / 100) % 7

def electionDay (nov : Nat) : Nat := (7 - nov % 7) % 7 + 2

def decemberWednesday (nov : Nat) : Nat := (9 - (nov + 30) % 7) % 7 + 1

def meetingDay (nov : Nat) : Nat := decemberWednesday nov + 13

def certificateDay (nov : Nat) : Nat := meetingDay nov - 6

def recoveryDay (nov : Nat) : Nat := decemberWednesday nov + 21

/-- Nov 2–8 is the unique week containing the Tuesday after the first Monday. -/
theorem election_calendar (nov : Nat) :
    2 ≤ electionDay nov ∧ electionDay nov ≤ 8 ∧ (nov + electionDay nov - 1) % 7 = 1 := by
  unfold electionDay
  omega

theorem december_calendar (nov : Nat) :
    14 ≤ meetingDay nov ∧ meetingDay nov ≤ 20 ∧
    (nov + 30 + meetingDay nov - 1) % 7 = 1 ∧
    certificateDay nov + 6 = meetingDay nov ∧
    recoveryDay nov = meetingDay nov + 8 ∧
    (nov + 30 + recoveryDay nov - 1) % 7 = 2 := by
  unfold recoveryDay certificateDay meetingDay decemberWednesday
  omega

theorem calendar_2024 :
    let n := novemberFirst 2024
    (electionDay n, certificateDay n, meetingDay n, recoveryDay n) = (5, 11, 17, 25) := by
  decide

structure Extension where
  popularVote : Bool
  modifiedByState : Bool
  extraordinary : Bool
  catastrophic : Bool
  necessitatedByForceMajeure : Bool
  priorLaw : Bool
  deriving Repr

def qualifies (e : Extension) : Bool :=
  e.popularVote && e.modifiedByState && e.extraordinary && e.catastrophic &&
    e.necessitatedByForceMajeure && e.priorLaw

/-- The supplied day is classified by the caller relative to the statutory day
and the state's actual modified voting period. -/
def appointmentTiming (priorLaw ordinaryDay inModifiedPeriod : Bool) (e : Extension) : Bool :=
  priorLaw && (ordinaryDay || (inModifiedPeriod && qualifies e))

theorem extraordinary_period_only (prior inside : Bool) (e : Extension) :
    appointmentTiming prior false inside e = true ↔
    prior = true ∧ inside = true ∧ e.popularVote = true ∧ e.modifiedByState = true ∧
    e.extraordinary = true ∧ e.catastrophic = true ∧
    e.necessitatedByForceMajeure = true ∧ e.priorLaw = true := by
  simp [appointmentTiming, qualifies, and_assoc]

def vacancyAuthorized (priorLaw vacancyAtMeeting filledUnderLaw : Bool) : Bool :=
  priorLaw && vacancyAtMeeting && filledUnderLaw

theorem late_law_no_vacancy (vacant filled : Bool) :
    vacancyAuthorized false vacant filled = false := by rfl

inductive Executive where
  | governor
  | dcMayor
  | designated (office : Nat)
  deriving Repr, DecidableEq

/-- 'overrideOffice' encodes an express requirement effective on election day. -/
def executive (dc : Bool) (overrideOffice : Option Nat) : Executive :=
  match overrideOffice with
  | some id => .designated id
  | none => if dc then .dcMayor else .governor

theorem executive_override (dc : Bool) (id : Nat) :
    executive dc (some id) = .designated id := by rfl

/-- Day zero is the electors' meeting. Negative values are earlier dates. -/
structure Certificate where
  id : Nat
  issuer : Executive
  issued : Int
  underPriorLaw : Bool
  namesAndCanvass : Bool
  stateSeal : Bool
  securityFeatures : Nat
  deriving Repr

def issuedUnderA1 (who : Executive) (c : Certificate) : Bool :=
  decide (c.issuer = who ∧ c.issued ≤ -6) && c.underPriorLaw

def properForm (c : Certificate) : Bool :=
  c.namesAndCanvass && c.stateSeal && decide (1 ≤ c.securityFeatures)

def executiveDelivery (immediate fastest : Bool) (copies : Nat) (receivedByElectors : Int) : Bool :=
  immediate && fastest && decide (copies = 6 ∧ receivedByElectors ≤ 0)

theorem executive_deadline (who : Executive) (c : Certificate)
    (h : issuedUnderA1 who c = true) : c.issued ≤ -6 := by
  simp [issuedUnderA1] at h
  exact h.1.2

theorem security_required (c : Certificate) (h : c.securityFeatures = 0) :
    properForm c = false := by simp [properForm, h]

/-- Only operative orders requiring issuance or revision are supplied.
The date belongs to the grant of relief, not to printing the certificate. -/
structure Relief where
  granted : Int
  target : Nat
  deriving Repr, DecidableEq

def controlling (orders : List Relief) : List Nat :=
  orders.filterMap fun r => if r.granted < 0 then some r.target else none

/-- The input is one state's submissions. An empty or conflicting set of
qualifying certificates needs review. Duplicate copies with one ID agree. -/
def consensus : List Nat → Option Nat
  | [] => none
  | id :: ids => if ids.all (· == id) then some id else none

def controllingCertificate (who : Executive) (cs : List Certificate)
    (orders : List Relief) : Option Nat :=
  match controlling orders with
  | [] => consensus (cs.filterMap fun c => if issuedUnderA1 who c then some c.id else none)
  | ids => consensus ids

theorem timely_relief_supersedes (who : Executive) (cs : List Certificate) (r : Relief)
    (h : r.granted < 0) : controllingCertificate who cs [r] = some r.target := by
  simp [controllingCertificate, controlling, h, consensus]

theorem late_relief_inert (who : Executive) (cs : List Certificate) (rs : List Relief)
    (r : Relief) (h : 0 ≤ r.granted) :
    controllingCertificate who cs (r :: rs) = controllingCertificate who cs rs := by
  simp [controllingCertificate, controlling, Int.not_lt.mpr h]

theorem conflicting_relief_review (who : Executive) (cs : List Certificate) (a b : Relief)
    (ha : a.granted < 0) (hb : b.granted < 0) (diff : a.target ≠ b.target) :
    controllingCertificate who cs [a,b] = none := by
  simp [controllingCertificate, controlling, ha, hb, consensus, Ne.symm diff]

theorem ordinary_certificate (who : Executive) (c : Certificate)
    (h : issuedUnderA1 who c = true) :
    controllingCertificate who [c] [] = some c.id := by
  simp [controllingCertificate, controlling, h, consensus]

/-- § 5(d) addresses procedure for existing suits. It supplies no cause of action. -/
structure Proceeding where
  aggrievedCandidate : Bool
  federalQuestion : Bool
  issuanceOrTransmission : Bool
  capitalDistrict : Bool
  circuitJudges : Nat
  districtJudges : Nat
  judgesFromRequiredCourts : Bool
  expedited : Bool
  deriving Repr

def expeditedApplies (p : Proceeding) : Bool :=
  p.aggrievedCandidate && p.federalQuestion && p.issuanceOrTransmission

def panelAndVenue (p : Proceeding) : Bool :=
  p.capitalDistrict && p.judgesFromRequiredCourts && p.expedited &&
    decide (p.circuitJudges = 2 ∧ p.districtJudges = 1)

theorem three_judge_panel (p : Proceeding) (h : panelAndVenue p = true) :
    p.circuitJudges + p.districtJudges = 3 := by
  simp [panelAndVenue] at h
  omega

/-- § 5(d)(1)(D). The modeled path is discretionary. No automatic appeal
or new cause of action follows from the panel procedure. -/
def directReview (p : Proceeding) (finalJudgment partyPetition certGranted : Bool) : Bool :=
  expeditedApplies p && finalJudgment && partyPetition && certGranted

def remandTarget (finalOrderDay : Int) := decide (finalOrderDay ≤ -1)

theorem no_automatic_appeal (p : Proceeding) (judgment petition : Bool) :
    directReview p judgment petition false = false := by simp [directReview]

/-- §§ 6 and 11 use the same retention and public-access requirements for
different records. Coverage of the entire required year is an input fact. -/
def archive (keptOneYear publicRecord openToInspection : Bool) : Bool :=
  keptOneYear && publicRecord && openToInspection

def meetingComplies (nov day : Nat) (inState placeUnderPriorLaw : Bool) : Bool :=
  decide (day = meetingDay nov) && inState && placeUnderPriorLaw

inductive Destination where
  | senatePresident
  | stateReserve
  | statePublic
  | archivesReserve
  | archivesPublic
  | districtJudge
  deriving Repr, DecidableEq

def route : List Destination :=
  [.senatePresident, .stateReserve, .statePublic, .archivesReserve, .archivesPublic, .districtJudge]

theorem six_distinct_destinations : route.length = 6 ∧ route.Nodup := by decide

structure Packet where
  signed : Bool
  twoLists : Bool
  ascertainmentAnnexed : Bool
  sealedTogether : Bool
  contentsCertified : Bool
  destination : Destination
  deriving Repr

def validPacket (p : Packet) : Bool :=
  p.signed && p.twoLists && p.ascertainmentAnnexed && p.sealedTogether && p.contentsCertified

/-- Order of the six packets is immaterial. Reserve and public copies have
different duties, even when sent to the same official. -/
def sentCorrectly (ps : List Packet) (immediate simultaneous fastest : Bool) : Bool :=
  immediate && simultaneous && fastest && decide (ps.length = 6) &&
    ps.all validPacket && route.all (fun d => (ps.map Packet.destination).contains d)

theorem annex_on_each (ps : List Packet) (a b c : Bool) (h : sentCorrectly ps a b c = true)
    (p : Packet) (hp : p ∈ ps) : p.ascertainmentAnnexed = true := by
  simp only [sentCorrectly, Bool.and_eq_true, List.all_eq_true] at h
  have hv := h.1.2 p hp
  simp [validPacket] at hv
  exact hv.1.1.2

inductive Requester where
  | senatePresident
  | archivist
  deriving Repr, DecidableEq

structure Receipt where
  meetingHeld : Bool
  byPresident : Bool
  byArchivist : Bool
  atSeat : Bool
  presidentAbsent : Bool
  deriving Repr

/-- Evaluate on the fourth Wednesday. § 12 checks the two named recipients,
§ 13 checks the seat of government. The output orders the appropriate routes. -/
def recovery (r : Receipt) : Option Requester × Option Requester :=
  let who := if r.presidentAbsent then Requester.archivist else .senatePresident
  (if r.meetingHeld && !r.byPresident && !r.byArchivist then some who else none,
   if r.meetingHeld && !r.atSeat then some who else none)

theorem recovery_requires_meeting (r : Receipt) (h : r.meetingHeld = false) :
    recovery r = (none, none) := by simp [recovery, h]

theorem both_recovery_routes (absent : Bool) :
    let who := if absent then Requester.archivist else .senatePresident
    recovery ⟨true, false, false, false, absent⟩ = (some who, some who) := by
  cases absent <;> rfl

/-- Duties after a § 12 request or a § 13 special messenger, evaluated
independently. Extra routes are outside this minimum-duty check. -/
structure Response where
  fastestRequest : Bool
  immediateFastestToPresident : Bool
  messengerSentToJudge : Bool
  judgeReturnedImmediatelyByMessenger : Bool
  deriving Repr

def recoveryDuties (r : Receipt) (x : Response) : Bool :=
  let (chief, judge) := recovery r
  (chief.isNone || (x.fastestRequest && x.immediateFastestToPresident)) &&
    (judge.isNone || (x.messengerSentToJudge && x.judgeReturnedImmediatelyByMessenger))

theorem chief_cannot_replace_judge (absent : Bool) (x : Response)
    (h : x.messengerSentToJudge = false) :
    recoveryDuties ⟨true,false,false,false,absent⟩ x = false := by
  simp [recoveryDuties, recovery, h]

end ECRA
