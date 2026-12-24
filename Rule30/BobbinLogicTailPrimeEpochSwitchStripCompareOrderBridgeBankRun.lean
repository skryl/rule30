import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankLoad

/-! Once loaded, the computed bit survives permanently. The arbitrary
lower word drives its changes and a neighbouring gate reads the live
bit on every ordinary tick. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank
open Carrier (Agree ray)

variable {x y : Row} {t n : Nat} {w : Nat → Bool} {q b : Bool}

def get (x : Row) (t n u : Nat) := ray x (t+u) (tap n)

def pulse (t n : Nat) (w : Nat → Bool) (u : Nat) :=
  ray seed (phase t n w+u) (↑(tap n)-2)

theorem follows (h : installed x t n w q) (u : Nat) :
    Agree (↑(tap n)-1) (ray x (t+u)) (ray seed (phase t n w+u)) := by
  rw [Carrier.add,Carrier.add]
  exact h.1.after u

theorem below (h : installed x t n w q) (u : Nat) :
    ray x (t+u) (↑(tap n)-1)=false := (follows h u _ (by omega)).trans (access t n w u)

theorem update (h : installed x t n w q) (u : Nat) :
    get x t n (u+1)=(pulse t n w u ^^ get x t n u) := by
  rw [get,←Nat.add_assoc,Carrier.advance,below h u,follows h u _ (by omega),
    localRule,Bool.false_or]
  rfl

theorem feed (h : installed x t n w q) (u : Nat) :
    ray x (t+u) (↑(tap n)+1)=true := by
  induction u with
  | zero => exact h.2.2
  | succ u ih =>
    rw [←Nat.add_assoc,Carrier.advance,
      show (↑(tap n):Int)+1-2=↑(tap n)-1 by omega,below h u,ih,localRule,Bool.or_true]
    rfl

theorem readEach (h : installed x t n w q) (u : Nat) :
    ray x (t+u+1) (↑(tap n)+2)=(!get x t n u) := by
  rw [Carrier.advance,Int.add_sub_cancel,show (↑(tap n):Int)+2-1=↑(tap n)+1 by omega,
    feed h u,localRule,Bool.true_or,Bool.xor_true]
  rfl

theorem select (h : installed x t n w q) (u : Nat) :
    let j : Int := ↑(tap n)+3
    ray x (t+u+2) j=(get x t n u && !ray x (t+u+1) j) := by
  dsimp only
  have g := feed h (u+1)
  rw [←Nat.add_assoc] at g
  rw [show t+u+2=t+u+1+1 by omega,Carrier.advance,
    show (↑(tap n):Int)+3-2=↑(tap n)+1 by omega,
    show (↑(tap n):Int)+3-1=↑(tap n)+2 by omega,readEach h u,
    g]
  simp [localRule]

theorem polarity (h : installed x t n w q) (u : Nat) :
    get x t n u=(q ^^ (ray seed (phase t n w) (tap n) ^^
      ray seed (phase t n w+u) (tap n))) := by
  induction u with
  | zero => simp only [get,Nat.add_zero,h.2.1,Bool.xor_self,Bool.xor_false]
  | succ u ih =>
    rw [update h u,ih,←Nat.add_assoc,Carrier.advance,access,localRule,Bool.false_or,pulse]
    simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem persist (hx : installed x t n w q) (hy : installed y t n w b) (u : Nat) :
    (get x t n u ^^ get y t n u)=(q ^^ b) := by
  rw [polarity hx,polarity hy]
  exact (show ∀r s a : Bool,(r ^^ a ^^ (s ^^ a))=(r ^^ s) by decide) _ _ _

theorem flips (h : installed x t n w q) (u : Nat) :
    get x t n (u+span n)=(!get x t n u) := by
  have g := (clock defect n).flip (phase t n w+u)
    (Nat.le_trans (enough t n w) (Nat.le_add_right _ _))
  rw [polarity h,polarity h,←Nat.add_assoc]
  unfold tap
  rw [g]
  exact (show ∀q a b : Bool,(q ^^ (a ^^ !b))=(!(q ^^ (a ^^ b))) by decide) _ _ _

theorem unchanged (h : installed x t n w q) (u : Nat) :
    Agree (↑(tap n)-1) (ray x (t+u+span n)) (ray x (t+u)) := by
  intro j l
  have a := (clock defect n).prior.later
    (Nat.le_trans (enough t n w) (Nat.le_add_right _ u))
  rw [Nat.add_assoc,follows h (u+span n) _ l,←Nat.add_assoc,a _ l,follows h u _ l]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank
