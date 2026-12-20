import Rule30.ComplexityPhase
import Rule30.BobbinRelayRailTwentyThreeParallelFieldFixedPower

/-!
How many distinct phases must a zero trigger visit? Every positive
return of the initial field before the requested range ends would
make a false output marker necessary at count zero.
-/
namespace Rule30.Complexity.Sweep
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
set_option Elab.async false

variable {α : Type} {n : Nat}
open RingScan
open ForwardLoom.Bobbin.Relay Shadow.Control
open Rail.Profile.Fifteen.Branch.Pick.Short.Twin Stage
open Rail.Profile.TwentyThree.ArrayBit.Parallel Field Pair.Trio.Logic Store
variable {x s : Tape} {i j : Nat}
open Rail Profile Fifteen.Branch.Pick.Short.Growth Machine.Fixed

namespace Trigger

theorem noReturn (g : Trigger n) (s : Tape) (p : 0<i) (l : i<2*n) :
    ¬∀j<g.width,fillTrace (stack i) (g.pack s) j=g.pack s j := by
  intro e
  obtain ⟨h,r⟩ := Machine.Fixed.launch i false (g.pack s)
  let x := Machine.Fixed.load i false (g.pack s)
  let k := 16+56*i
  have b : 2≤k := by unfold k;omega
  have u : Running (steps x g.ticks) (k+g.width) i false := by
    have a := (g.works (by omega) l h r).1
    rw [decide_eq_false (by omega : i≠0)] at a
    exact a
  let y := steps x (12*i)
  let z := Rec.concat y k (g.pack s)
  have t : ∀j<g.width,drop y k j=g.pack s j := by
    unfold y
    rw [Repeat.before,show trace _ _ _=stack i from h.pulses,r]
    exact e
  have eq : ∀ j<k+g.width,y j=z j := by
    intro j hj
    by_cases a : j<k
    · exact (if_pos a).symm
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k≤j)
    change drop y k j=drop z k j
    rw [t j (by omega),show drop z k=g.pack s from Rec.tail _ _ _]
  have a : Running y k 0 false := Running.delay (i:=i) h
  have c : Running z k 0 false := localState b a (fun j hj=>eq j (by omega))
  have u0 : Running (steps z g.ticks) (k+g.width) 0 true :=
    (g.works b (by omega) c (Rec.tail y (g.pack s) k)).1
  have u1 : Running (steps y g.ticks) (k+g.width) 0 false := by
    unfold y
    rw [←steps_add,Nat.add_comm,steps_add]
    exact Running.delay (i:=i) u
  have wrong := (Machine.Fixed.unique (by omega) (localState (by omega) u1 (tickSame eq _)) u0).2
  contradiction

theorem required (g : Trigger n) : 2*n≤2^g.width := by
  apply Nat.le_of_not_lt
  exact fun l=> g.noReturn Field.empty (Nat.pow_pos (by decide)) l (restores _ _)

end Trigger
end Rule30.Complexity.Sweep
