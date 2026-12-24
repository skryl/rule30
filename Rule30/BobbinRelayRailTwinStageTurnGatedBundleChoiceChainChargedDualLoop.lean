import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualRoute
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedTwins
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedFixed

/-!
The signed relay runs every charged counter table with sufficient room,
including the fixed universal interpreter. Its moving probes and
coincidence tests are still outside Rule 30.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

namespace Dual

open Flow.Paths (Point)

variable {M : Machine} {G i n : Nat} {x : Row} {p : Point}

inductive Visit : Row → Nat → Nat → Nat → Point → Prop
  | first {x G d} : Visit x G d 0 (0,0)
  | next {x G d k p q} : cycle x G d p →
      Visit (Flow.Relay.move x p) G d k q → Visit x G d (k+1) (Flow.Paths.join p q)

def detects (x : Row) (G d : Nat) :=
  ∃n p, Visit x G d n p ∧ alarm (Flow.Relay.move x p) G

theorem sameVisits (h : Room M G) (f : Live x M G i) :
    Visit x G M.d n p ↔ AtPort x G M.d n p := by
  induction n generalizing i x p with
  | zero =>
    constructor
    · intro v;cases v;exact .first
    intro v;cases v;exact .first
  | succ n ih =>
    constructor
    · intro v
      cases v with
      | next w z =>
        have r := (equivalentRoute h f).mp w
        exact .next r ((ih (returned h.1 f r).2).mp z)
    intro v
    cases v with
    | next w z =>
      exact .next ((equivalentRoute h f).mpr w) ((ih (returned h.1 f w).2).mpr z)

theorem always (h : Room M G) (f : Live x M G i) (n : Nat) :
    ∃p,Visit x G M.d n p ∧ n≤p.1 ∧
      Live (Flow.Relay.move x p) M G (iterateSource M.next i n) ∧
      ∀q,Visit x G M.d n q → q=p := by
  obtain ⟨p,l⟩ := total h.1 f n
  have k := invariant h.1 f l
  exact ⟨p,(sameVisits h f).mpr l,k.1,k.2,fun _ u => unique h.1 f ((sameVisits h f).mp u) l⟩

theorem sameAlarm (h : Room M G) (f : Live x M G i) :
    detects x G M.d ↔ Charged.detects x G M.d := by
  simp only [detects,Charged.detects,sameVisits h f]

theorem exact (h : Room M G) (f : Live x M G i) :
    detects x G M.d ↔ Halts M.next M.done i :=
  (sameAlarm h f).trans (Charged.exact h.1 f)

theorem opposite :
    cycle (twin 0) 4 2 (987360,1448928) ∧ cycle (twin 1) 4 2 (1974585,2897856) ∧
    ¬detects (twin 0) 4 2 ∧ detects (twin 1) 4 2 := by
  have h := smallRoom (b:=0) (by decide)
  have g := smallRoom (b:=1) (by decide)
  have f : Live (twin 0) (pair 0) 4 0 := seed ..
  have v : Live (twin 1) (pair 1) 4 0 := seed ..
  obtain ⟨a,b,_,_,e,t⟩ := Charged.opposite
  exact ⟨(equivalentRoute h f).mpr a,(equivalentRoute g v).mpr b,
    fun r => e ((sameAlarm h f).mp r),(sameAlarm g v).mpr t⟩

theorem interpreterRoom : Room interpreterRows budget := by
  refine ⟨spacious _,?_⟩
  change 2*radix≤budget
  rw [dimensions.1,dimensions.2.1]
  decide

theorem correct (p : Two.CM.Table) (s : Two.CM.State) :
    detects (rowAt (instanceCode p s)) budget radix ↔ Two.CM.Terminates p s :=
  (sameAlarm interpreterRoom (loads _)).trans (Charged.correct p s)

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
