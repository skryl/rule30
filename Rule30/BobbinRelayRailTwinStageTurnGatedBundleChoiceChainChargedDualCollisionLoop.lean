import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollisionRoute

/-!
Every signed transition now repeats with payment decoded solely from
consecutive guard samples. This includes the fixed two-counter table.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 4200
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

namespace Dual

namespace Collision

open Flow.Paths (Point)

variable {M : Machine} {G i n : Nat} {x : Row} {p : Point}

inductive Visit : Row → Nat → Nat → Nat → Point → Prop
  | first {x G d} : Visit x G d 0 (0,0)
  | next {x G d k p q} : cycle x G d p →
      Visit (Flow.Relay.move x p) G d k q → Visit x G d (k+1) (Flow.Paths.join p q)

def detects (x : Row) (G d : Nat) :=
  ∃n p, Visit x G d n p ∧ alarm (Flow.Relay.move x p) G

theorem precisely (h : Room M G) (f : Live x M G i) :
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
  exact ⟨p,(precisely h f).mpr l,k.1,k.2,fun _ u => unique h.1 f ((precisely h f).mp u) l⟩

theorem sameAlarm (h : Room M G) (f : Live x M G i) :
    detects x G M.d ↔ Charged.detects x G M.d := by
  simp only [detects,Charged.detects,precisely h f]

theorem exact (h : Room M G) (f : Live x M G i) :
    detects x G M.d ↔ Halts M.next M.done i :=
  (sameAlarm h f).trans (Charged.exact h.1 f)

theorem opposite :
    cycle (twin 0) 4 2 (987360,1448928) ∧ cycle (twin 1) 4 2 (1974585,2897856) ∧
    ¬detects (twin 0) 4 2 ∧ detects (twin 1) 4 2 := by
  have h := smallRoom (b:=0) (by decide)
  have g := smallRoom (b:=1) (by decide)
  have f : Live (twin 0) (Charged.pair 0) 4 0 := seed ..
  have v : Live (twin 1) (Charged.pair 1) 4 0 := seed ..
  obtain ⟨a,b,_,_,e,t⟩ := Charged.opposite
  exact ⟨(equivalentRoute h f).mpr a,(equivalentRoute g v).mpr b,
    fun r => e ((sameAlarm h f).mp r),(sameAlarm g v).mpr t⟩

theorem correct (p : Two.CM.Table) (s : Two.CM.State) :
    detects (rowAt (instanceCode p s)) budget radix ↔ Two.CM.Terminates p s :=
  (sameAlarm interpreterRoom (loads _)).trans (Charged.correct p s)

end Collision

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
