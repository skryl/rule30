import Rule30.BobbinRelayRailFifteenProgram

/-!
The live nonzero bit and the two current order bits occur in the same
unmodified Rule 30 row. Dates and locations depend only on the order
number. These are scheduled observations on a moving ray.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 2000000

def bound (j : Nat) := cut j+474
def depth (j r : Nat) := 45*j+(15*r+1)
def clock (j r : Nat) := date (bound j) (depth j r)
def location (j r n : Nat) : Int := ↑(clock j r)-↑n
def socket (f : Script) (j r n : Nat) :=
  run (row (initial f)) (clock j r) (location j r n)

variable {f : Script} {j r n : Nat}

theorem fits (f : Script) (j : Nat) : count f j≤j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [count,allowance]
    cases f (2*j) <;> cases f (2*j+1) <;> simp [Bool.toNat] <;> omega

theorem sample (f : Script) (l : r≤j) (a : n<bound j) :
    socket f j r n=passes (passes (initial f) (45*j)) (15*r+1) n := by
  rw [←passes_add]
  simpa only [socket,location,clock,depth,atTime,Cascade.frame,Int.zero_add] using
    observe (initial f) (bound j) (depth j r) n (by unfold depth bound cut;omega) a

theorem comparison (ok : Safe f j) (l : r≤count f j) :
    socket f j r (cut j-1)=(count f j != r) := by
  have h := (execute ok).value
  rw [show cut j=cut j-1+1 by unfold cut;omega] at h
  exact (sample f (Nat.le_trans l (fits f j)) (by unfold bound;omega)).trans (read h l)

theorem identifies (b : Bool) (q : Carry) :
    send q (record b) 30=b := by cases b <;> cases q <;> decide +kernel

theorem pins (ok : Safe f j) :
    socket f j 0 (cut j-1)=(count f j != 0) ∧
    socket f j 0 (cut j+30)=f (2*j) ∧
    socket f j 0 (cut j+237+30)=f (2*j+1) := by
  have v := (execute ok).future.next
  refine ⟨comparison ok (Nat.zero_le _),?_,?_⟩
  · exact (sample f (Nat.zero_le _) (by unfold bound;omega)).trans
      ((v.1.send 30 (by decide)).trans (identifies _ _))
  · exact (sample f (Nat.zero_le _) (by unfold bound;omega)).trans
      ((v.2.next.1.send 30 (by decide)).trans (identifies _ _))

theorem order (j r s : Nat) (l : s≤j+1) :
    clock j r<clock (j+1) s := by
  have h : clock j r≤clock j 0 := by unfold clock date depth;omega
  apply Nat.lt_of_le_of_lt h
  rw [clock,clock,show depth (j+1) s=depth j 0+(45+15*s) by unfold depth;omega]
  exact (Rec.elapsed (fun _ => false) _ _ _ _ 0 (by unfold bound depth cut;omega)
    (by unfold bound cut;omega) (by unfold bound;omega)).1

theorem unbounded (j : Nat) : count (fun _ => true) j=j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [count,ih,allowance];rfl

theorem periodic (j r : Nat) (l : r≤j) :
    socket (fun _ => true) j r (cut j-1)=(j != r) := by
  have ok : Safe (fun _ => true) j := by
    intro i _
    rw [allowance,unbounded];simp
  rw [comparison ok (by rwa [unbounded]),unbounded]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen
