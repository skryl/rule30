import Rule30.BobbinLogicReturnPowerRotate
import Rule30.BobbinLogicReturnTransferRead

/-! The digit 4 survives on every tested short history but has a
31-phase history killing all of its powers. This gives a strict
upper bound on the power-support fraction for [0]. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Power
open Action (act below rep)
open Energy (mass alive)
set_option Elab.async false

theorem ceiling (u : Tape) (n : Nat) : volume n u≤5^n := by
  have h (w : Tape) : alive w≤1 := by rw [alive];split <;> decide
  have e := Energy.count.mono n (rep u (5^n)) h
  rwa [Energy.count.const,Nat.mul_one] at e

theorem miss (u s : Tape) (n : Nat) (l : s.length=n)
    (h : mass (below (rep u (5^n)) s)=0) : volume n u<5^n := by
  let z : Tape → Nat := fun w => 1-alive w
  have c : (fun w => alive w+z w)=(fun _ => 1) := by
    funext w
    unfold z alive
    split <;> decide
  have a := Energy.count.add n (rep u (5^n)) alive z
  rw [c,Energy.count.const,Nat.mul_one] at a
  have e := Energy.count.one z (rep u (5^n)) s
  rw [l] at e
  change 1-alive (below (rep u (5^n)) s)≤_ at e
  rw [alive,h,if_pos rfl] at e
  unfold volume
  omega

theorem lost (m : Nat) :
    mass (below (rep [4] (5*m)) (Transfer.take 3))=0 := by
  rw [Action.rep.mul]
  have e := (Scale.copies (Transfer.unit 3) m).2
  rw [show below (rep (rep [4] 5) m) (Transfer.take 3)=rep [3] m from e,
    Energy.mass.repEq,show mass [3]=0 by rfl,Nat.mul_zero]

theorem atLength (n : Nat) (l : (Transfer.take 3).length=n+1) :
    volume (n+1) [4]<5^(n+1) := by
  apply miss _ _ _ l
  rw [Nat.pow_succ']
  exact lost _

theorem loss : volume 31 [4]<5^31 := atLength 30 rfl

theorem half (n : Nat) : 2*volume n [0]≤5^n+3^n := by
  induction n with
  | zero => rw [zero];decide
  | succ n ih =>
    rw [recurrence,Nat.pow_succ,Nat.pow_succ]
    have a := ceiling [4] n
    omega

theorem strictAt (k n : Nat) (a : volume k [4]<5^k) :
    2*volume (k+1+n) [0]<5^(k+1+n)+3^(k+1+n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero,recurrence,Nat.pow_succ,Nat.pow_succ]
    have b := half k
    omega
  | succ n ih =>
    rw [Nat.add_succ,recurrence,Nat.pow_succ,Nat.pow_succ]
    have e := ceiling [4] (k+1+n)
    omega

theorem strict (n : Nat) : 2*volume (32+n) [0]<5^(32+n)+3^(32+n) :=
  strictAt 31 n loss

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Power
