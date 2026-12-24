import Rule30.BobbinLogicDepthCarryTrace

/-! The first answer reappears on an individual cell at the next epoch or one tick later. One polarity and one delay work for all inputs and visits. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
open Carrier (ray)
open Range (Admits Pulse Inputs)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

/-- Choose between the first two ticks of the next epoch using the two
possible offsets of the moving target. No input data are needed. -/
def delayBit (a b : Bool) (p d : Nat) :=
  codeAt a b p d false p == codeAt a b p d true p

def turn (a b : Bool) (p d : Nat) := p+(delayBit a b p d).toNat

def polarity (a b : Bool) (p d : Nat) := codeAt a b p d false (turn a b p d)

theorem soon (a b : Bool) (p d : Nat) :
    turn a b p d=p ∨ turn a b p d=p+1 := by
  unfold turn
  cases delayBit a b p d <;> simp

variable {a b : Bool} {p d : Nat} {z : Row}

theorem inputRule (r : Record (program a b) p d) (u : Bool) :
    codeAt a b p d u (turn a b p d)=(u ^^ polarity a b p d) := by
  unfold polarity turn delayBit
  by_cases v : codeAt a b p d false p=codeAt a b p d true p
  · rw [beq_iff_eq.mpr v,show true.toNat=1 from rfl,codeAt,codeAt,cleared r]
    cases u
    · simp
    rw [v]
    simp [Bool.xor_comm,Bool.xor_assoc]
  have e : (codeAt a b p d false p == codeAt a b p d true p)=false := by
    simp [v]
  rw [e,show false.toNat=0 from rfl,Nat.add_zero]
  cases u
  · simp
  exact (show ∀x y : Bool,x≠y → y=(true ^^ x) by decide) _ _ v

def firstAnswer (x : Row) (d : Nat) := cell x (lag d+1) (d+2)

theorem write (r : Record (program a b) p d) (h : Admits a b d z) (n : Nat) :
    let x := epoch z p (2*n+1)
    firstAnswer x d=(targetBit x d ^^ recordBit x d) :=
  (Range.simultaneous (Range.pulse r h n) (y:=cell (epoch z p (2*n+1)) (lag d+1) (d+3))
    (x:=targetBit (epoch z p (2*n+1)) d) (u:=recordBit (epoch z p (2*n+1)) d)
    ⟨rfl,rfl,rfl⟩).2

theorem returns (r : Record (program a b) p d) (h : Admits a b d z) (n : Nat) :
    let x := epoch z p (2*n+1)
    let t := turn a b p d
    cell x t (d+1)=(recordBit x d ^^ mask a b p d t) ∧
      cell x t (d+2)=(firstAnswer x d ^^ polarity a b p d) := by
  have f := write r h n
  have g := transit r h n (turn a b p d)
  dsimp only at f g ⊢
  rw [f,Bool.xor_assoc]
  rw [inputRule r] at g
  exact g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
