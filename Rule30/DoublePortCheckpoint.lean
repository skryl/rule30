import Rule30.DoublePortWideCommand
import Rule30.DoublePortResidue

/-!
Six taps recognize command numbers divisible by 64. Four are
the phase digits. The other two check B modulo four. No stored
table bits are needed for this initial alignment.
-/
namespace Rule30.Double.Depth
open Ruler Rotor.Front.Pair.Compass
open Switch (Strip)
open Mask (Table)

def checkpoint (x : Row) :=
  !x 12 && !x 9 && !frame x 19 6 && !frame x 10 4 && !x 3 && !frame x 14 1

private theorem phase (a : Fin 16) :
    (!a.val.testBit 0 && !a.val.testBit 1 && !a.val.testBit 2 && !a.val.testBit 3)=decide (a=0) := by
  revert a
  decide +kernel

theorem checkpoint_iff (m : Table) (s : State) {x : Row} (h : Strip x 0 (Wide.code m s)) :
    checkpoint x=true ↔ s.a=0 ∧ s.b%4=0 := by
  obtain ⟨a,b,c,d⟩ := Mask.digits m s (Wide.upper m s h)
  change x 12=_ at a
  change x 9=_ at b
  change frame x 19 6=_ at c
  change frame x 10 4=_ at d
  have p : x 3=s.p := (Wide.command m s h).1
  have u : frame x (Wide.bDelay s.a) 1=Wide.high s.b := (Wide.digits m s h).1
  rw [checkpoint,a,b,c,d,p,phase]
  by_cases e : s.a=0
  · rw [e,show Wide.bDelay 0=14 by decide] at u
    simp [e,u,State.p,Wide.high]
    omega
  simp [e]

private theorem same_ab (m : Table) (s r : State) (a : s.a=r.a) (b : s.b=r.b) (n : Nat) :
    (iterateSource (Mask.step m) s n).a=(iterateSource State.next r n).a ∧
    (iterateSource (Mask.step m) s n).b=(iterateSource State.next r n).b := by
  induction n generalizing s r with
  | zero => exact ⟨a,b⟩
  | succ n ih =>
    rw [iterateSource,iterateSource]
    apply ih <;> simp only [Mask.step,State.next,a,b]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem cycle : ∀ n : Fin 64, let s := iterateSource State.next (start 0) n.val
    s.a=0 ∧ s.b%4=0 ↔ n.val=0 := by
  decide +kernel

theorem calendar (m : Table) (c n : Nat) :
    let s := Mask.atTime m (start c) n
    s.a=0 ∧ s.b%4=0 ↔ 64 ∣ n := by
  let r := Mask.atTime m (start c) ↑(n%64:Nat)
  have t : Mask.atTime m (start c) n =
      Mask.atTime m r (32*(2*↑(n/64:Nat))) := by
    unfold r
    rw [Mask.atTime_add,show (↑(n%64:Nat):Int)+32*(2*↑(n/64:Nat))=↑n by omega]
  have z := cycle ⟨n%64,by omega⟩
  obtain ⟨a,b⟩ := same_ab m (start c) (start 0) rfl rfl (n%64)
  rw [t,Mask.atTime_block]
  simp only [show (r.b-30*(2*↑(n/64:Nat)))%4=r.b%4 by omega]
  unfold r
  rw [Mask.atTime_nat,a,b,Nat.dvd_iff_mod_eq_zero]
  exact z

def wait (x : Row) := Odometer.first (fun i => checkpoint (frame x (64*i))) 63

theorem wait_bound (x : Row) : wait x≤63 := (Odometer.first_spec ..).1

variable {x : Row} (m : Table) (c : Nat) (h : Strip x 0 (Wide.code m (start c)))
include h

theorem running (n : Nat) :
    Strip (frame x (64*n)) 0 (Wide.code m (Mask.atTime m (start c) n)) := by
  rw [Mask.atTime_nat,← Wide.code_steps]
  exact h.after _

theorem wait_dvd (n : Nat) : 4096 ∣ 64*n+64*wait (frame x (64*n)) := by
  let f := fun i => checkpoint (frame (frame x (64*n)) (64*i))
  have test (i : Nat) : f i=true ↔ 64 ∣ n+i := by
    unfold f
    rw [← add,← Nat.mul_add,checkpoint_iff m _ (running m c h _)]
    exact calendar m c _
  obtain ⟨l,r,e⟩ := Odometer.first_spec f 63
  have on : f (Odometer.first f 63)=true := by
    cases z : f (Odometer.first f 63) with
    | true => rfl
    | false =>
      have k := e z
      let u := (64-n%64)%64
      have lit : f u=true := (test u).mpr (by unfold u;omega)
      by_cases b : u<63
      · have q : f u=false := r _ (by omega)
        rw [q] at lit
        exact Bool.noConfusion lit
      rw [show u=Odometer.first f 63 by unfold u at *;omega,z] at lit
      exact Bool.noConfusion lit
  have d := (test _).mp on
  change 4096 ∣ 64*n+64*Odometer.first f 63
  omega

end Rule30.Double.Depth
