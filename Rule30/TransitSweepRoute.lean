import Rule30.TransitSweepGate

/-!
The receiver K of one gate becomes the control of the next one.
For each of the four launch classes reserve one of two possible
delays, calibrated on just one block. On every later block the
answer and its subsequent control complement in lockstep. Delays
identify visits in the unmodified space-time diagram.
-/
namespace Rule30.Transit.Sweep

def correction (d : Device) (n r : Nat) :=
  (output d n r ^^ bank d (n+1) 0 0).toNat

def route (d : Device) (n q : Nat) := q/4+correction d n (q%4)

def moment (d : Device) (n q : Nat) := launch n (start d n) q

def duration (d : Device) (n r : Nat) :=
  moment d (n+1) (correction d n r)-moment d n r

variable (d : Device) (n q r u : Nat)

theorem correction.small : correction d n r≤1 := by
  unfold correction
  cases (_ ^^ _) <;> decide

theorem route.block (lt : r<4) : route d n (r+4*u)=u+correction d n r := by
  unfold route
  rw [show (r+4*u)%4=r by omega,show (r+4*u)/4=u by omega]

theorem pass.block : bank d (n+1) (u+correction d n r) 0=output d n (r+4*u) := by
  have flip (v : Nat) : bank d (n+1) (v+1) 0= !bank d (n+1) v 0 :=
    bank.digital d _ 0 v
  induction u with
  | zero =>
    rw [Nat.zero_add,correction]
    change bank d (n+1) (output d n r ^^ bank d (n+1) 0 0).toNat 0=output d n r
    have e : bank d (n+1) 1 0= !bank d (n+1) 0 0 := flip 0
    cases a : output d n r <;> cases b : bank d (n+1) 0 0 <;>
      first | exact b | exact e.trans (by simp [b])
  | succ u ih =>
    rw [Nat.add_right_comm u,flip,ih,Nat.mul_succ,← Nat.add_assoc,output,output,hit.flip]

theorem pass : bank d (n+1) (route d n q) 0=output d n q := by
  have h := pass.block d n (q%4) (q/4)
  rw [Nat.mod_add_div] at h
  exact h

theorem moment.block :
    moment d n (r+4*u)=moment d n r+period (n+1)*u := by
  rw [moment,moment,launch.add,period.next,Nat.mul_assoc]

theorem duration.long (lt : r<4) : flight d n+1<duration d n r := by
  have per := period.pos n
  have h := start.later d n
  have small := Nat.mul_lt_mul_of_pos_left lt per
  rw [period.next] at h
  unfold duration moment launch
  omega

theorem timing :
    moment d (n+1) (route d n q)=moment d n q+duration d n (q%4) := by
  have a := duration.long d n (q%4) (by omega)
  have eq := moment.block d n (q%4) (q/4)
  rw [Nat.mod_add_div] at eq
  rw [eq,route,Nat.add_comm (q/4),moment,launch.add]
  unfold duration moment at *
  omega

theorem chronological :
    moment d n q+flight d n+1<moment d (n+1) (route d n q) := by
  rw [timing]
  have := duration.long d n (q%4) (by omega)
  omega

end Rule30.Transit.Sweep
