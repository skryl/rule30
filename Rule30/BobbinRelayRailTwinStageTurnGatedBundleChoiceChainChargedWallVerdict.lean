import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedWallVisit
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedFixed

/-! All future visits, scheduled signals and verdicts agree for the common reader. This includes one fixed periodic motion for all instances of the counter interpreter. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Frontier
open Two.Residue Tag.Return.Needle
open Flow.Paths (Point tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {G i n : Nat} {x : Row} {p : Point}

theorem together (b : Point → Bool) (p q : Point) :
    away b (Flow.Paths.join p q)=away (away b p) q := by
  funext r
  simp only [away,Flow.Paths.join,Nat.add_assoc]

theorem positioned (h : Fits M G) (f : Live x M G i) (u : AtPort x G M.d n p) :
    away (sample M G i) p=sample M G (iterateSource M.next i n) := by
  induction n generalizing i x p with
  | zero =>
    cases u
    change away (sample M G i) (0,0)=sample M G i
    funext q
    simp [away,Flow.Paths.join]
  | succ n ih =>
    cases u with
    | next s v =>
      rw [together,(landing h f).mp s,rearmed h]
      exact ih (returned h f s).2 v

def fires (b : Point → Bool) (G d : Nat) :=
  ∃n p,Visits b G d n p ∧ ring (away b p) G

theorem onRule (x : Row) (G d : Nat) :
    fires (tap x) G d ↔ detects x G d := by
  have e (p : Point) : away (tap x) p=tap (Flow.Relay.move x p) :=
    funext fun q => (absolute x p q).symm
  unfold fires detects
  simp only [rule30,e]
  rfl

theorem everyReport (h : Fits M G) (f : Live x M G i) (n : Nat) (p : Point) :
    Visits (sample M G i) G M.d n p ∧ ring (away (sample M G i) p) G ↔
    Visits (tap x) G M.d n p ∧ ring (away (tap x) p) G := by
  rw [sameVisit h f,rule30]
  by_cases v : AtPort x G M.d n p
  · have e : away (tap x) p=tap (Flow.Relay.move x p) :=
      funext fun q => (absolute x p q).symm
    rw [positioned h f v,sameAlarm h (invariant h f v).2,e]
    rfl
  simp [v]

theorem replace (h : Fits M G) (f : Live x M G i) :
    fires (sample M G i) G M.d ↔ fires (tap x) G M.d := by
  simp only [fires,everyReport h f]

theorem unrestricted (h : Fits M G) (i : Nat) :
    fires (sample M G i) G M.d ↔ Halts M.next M.done i := by
  rw [replace h (seed M G i),onRule,Charged.exact h (seed M G i)]

open Rule30.DoubleRelay.Bobbin

theorem fixed (c : Two.CM.Table) (s : Two.CM.State) :
    let z := instanceCode c s
    let b := sample interpreterRows budget (encoded z)
    (∀n p, Visits b budget radix n p ↔ AtPort (rowAt z) budget radix n p) ∧
    (fires b budget radix ↔ reports (rowAt z)) ∧
    (fires b budget radix ↔ Two.CM.Terminates c s) := by
  have h : Fits interpreterRows budget := spacious Universal.program
  intro z b
  have e : fires b budget radix ↔ reports (rowAt z) :=
    (replace h (loads z)).trans (onRule ..)
  exact ⟨sameVisit h (loads z),e,e.trans (correct c s)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Frontier
