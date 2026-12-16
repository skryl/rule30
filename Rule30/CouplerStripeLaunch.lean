import Rule30.CouplerStripeGate
import Rule30.CouplerStripePrev

/-! An exact finite-patch family. All rows use the same two periodic
backgrounds. The two-word test succeeds up to the chosen instant,
then fails at the next position. -/
namespace Rule30.Coupler.Stripe
open Center.Reverse (word short)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y z : Row} {a b i : Int} {m n t : Nat}

def bg (a : Int) : Row := fun i => decide ((i-a)%2=1)
def goal (a : Int) : Row := fun i =>
  if i<a ∨ a+15≤i then bg a i else raw a 0x28f1 i
def launch (a : Int) (n : Nat) :=
  earlier (goal (a+4*↑n)) (bg a) (a+4*↑n+15) n

theorem even (a : Int) : Alt (bg a) := by
  intro i
  rw [bg,bg,Bool.eq_iff_iff,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem face (a : Int) (n : Nat) : bg (a+4*↑n)=bg a := by
  funext i
  rw [bg,bg,decide_eq_decide]
  omega

theorem goalWord (a : Int) (j m : Nat) (b : j+m≤15) :
    word (goal a) (a+↑j) m=(0x28f1>>>j)%2^m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases l : i<m
  · rw [word_bit _ _ l,goal,if_neg (by omega),raw,decide_eq_true l,
      Bool.true_and,Nat.testBit_shiftRight,show (a+↑j+↑i-a).toNat=j+i by omega]
  rw [decide_eq_false l,Bool.false_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (short ..) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem installed (a : Int) : Gate (goal a) (bg a) a := by
  refine ⟨even _,by simp [bg],fun _ l => if_pos (.inl l),.inl ?_⟩
  have u := goalWord a 0 10 (by decide)
  rwa [Int.natCast_zero,Int.add_zero,show ((0x28f1:Nat)>>>0)%2^10=0xf1 by decide] at u

theorem exit (a : Int) : word (step (goal a)) (a+4) 10=0x2d1 := by
  rw [show a+4=a+↑(3:Nat)+1 by omega,packed,goalWord _ _ _ (by decide)]
  rfl

theorem given (a : Int) (n : Nat) :
    run (launch a n) n=goal (a+4*↑n) ∧ Tail (launch a n) (bg a) (a+3*↑n+15) := by
  have g : Tail (goal (a+4*↑n)) (bg a) (a+4*↑n+15) := by
    intro i l
    rw [goal,if_pos (.inr l),face]
  rw [launch,show a+3*↑n+15=a+4*↑n+15-↑n by omega]
  exact preimage (even a) g n

theorem through (a : Int) (e : t≤n) :
    Gate (run (launch a n) t) (bg a) (a+4*↑t) := by
  have g := installed (a+4*↑n)
  rw [face,←(given a n).1,show n=t+(n-t) from by omega,run_add] at g
  have y := rewind g
  rw [show t+(n-t)=n by omega,show a+4*↑n-4*↑(n-t:Nat)=a+4*↑t by omega] at y
  exact y

theorem release (a : Int) (n : Nat) :
    ¬Gate (run (launch a n) (n+1)) (bg a) (a+4*↑(n+1:Nat)) := by
  intro h
  have v := h.2.2.2
  rw [run,(given a n).1,show a+4*↑(n+1:Nat)=a+4*↑n+4 by omega,exit,Form] at v
  omega

end Rule30.Coupler.Stripe
