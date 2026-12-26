import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerArrival

/-! A free western receiver sees an exact first hit,
including all previous ticks of its quiet carrier. The time of contact
and one physical bit recover the quotient and remainder. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 3400
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
variable {x : Row} {n k m p w t r : Nat} {h : Bool} {s : RingScan.Tape}

theorem odd (k : Nat) : date k%2=1 := by unfold date age;omega

theorem residue (k : Nat) : date k%4=1+2*(upper k).toNat := by
  have f := value (k/2)
  unfold date age upper
  omega

theorem Output.first (a : Output x n k) :
    trit x n (date k)≠turn (date k) ∧
    frame x (date k) (1-↑n)=low k ∧
    frame x (date k+1) (1-↑n)=false := by
  have z := a.active 0 (by cases low k <;> decide)
  have y := a.active 1 (by cases low k <;> decide)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at z
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add] at y
  rw [Quad.Pulse.Beat.Toggle.trit,z,turn,odd]
  cases f : low k <;> rw [f] at z y <;>
    cases u : frame x (date k) (1-↑n) <;>
    cases v : frame x (date k+1) (1-↑n) <;>
    cases b : frame x (date k) (2-↑n) <;>
    cases c : frame x (date k+1) (2-↑n) <;>
    rw [u,b] at z <;> rw [v,c] at y <;>
    first | contradiction | decide

theorem Output.decode (a : Output x n k) :
    (date k-453)/58=k/2 ∧
    2*((date k-453)/58)+(frame x (date k) (1-↑n)).toNat=k := by
  have h : (date k-453)/58=k/2 := by
    unfold date age
    cases decide (k%2=1) <;> simp <;> omega
  rw [h,a.first.2.1]
  exact ⟨rfl,(value k).symm⟩

theorem Output.drive (a : Output x n k) (e : t%2=0) (l : t+r≤date k) :
    Shows (frame x t) n (wave r) := by
  intro i d
  simp only [wave,List.length_map,List.length_range] at d
  simp only [wave,List.getElem_map,List.getElem_range]
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
  refine (a.quiet _ (by omega)).trans ?_
  unfold turn
  rw [show (t+i)%2=i%2 by omega]

theorem Output.receiver (a : Output x n k) (g : Strip x n m w) (hp : p%2=0)
    (f : advance (wave p) w%2^m=w) (j : date k%p=r) :
    Strip (frame x (date k)) n m (advance (wave r) w) := by
  have q : ∀i,(wave i).length=i := by simp [wave]
  have z : p*(date k/p)+r=date k := by rw [←j,Nat.div_add_mod]
  have even (u : Nat) : p*u%2=0 := by rw [Nat.mul_mod,hp];simp
  have v : Strip (frame x (p*(date k/p))) n m w := by
    rw [←q p]
    apply g.repeat
    · intro i
      conv => rhs;rw [←f,Nat.testBit_mod_two_pow]
      simp [i.isLt]
    intro i l
    rw [q] at l ⊢
    apply a.drive (even i)
    have d := Nat.mul_le_mul_left p (show i+1≤date k/p by omega)
    rw [Nat.mul_succ] at d
    omega
  have u := v.apply (a.drive (even _) (r:=r) (Nat.le_of_eq z))
  rw [←Ruler.add,q,z] at u
  exact u
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
