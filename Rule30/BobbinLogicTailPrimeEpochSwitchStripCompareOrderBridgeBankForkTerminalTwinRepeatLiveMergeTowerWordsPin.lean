import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsReady

/-! Two adjacent literal inputs in either parity of the switch.
Both compute the same AND at tick three and enter the same
autonomous recurring hold/complement circuit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
open Carrier (ray Agree)
set_option maxHeartbeats 4000000

def upper (odd : Bool) := if odd then 58285 else 58286

def code (o a b : Bool) := word low 0 58288 ^^^
    ((a.toNat <<< upper o) ||| ((!(b ^^ o)).toNat <<< (upper o-1)))

def start (o a b : Bool) := tape (code o a b)

def send (o a b : Bool) (y : Row) : Row := fun i =>
  if i≤58272 then initial wave false i else if i≤58287 then start o a b i else y i

def check (o a b : Bool) :=
  let v := code o a b
  (v.testBit (upper o) == (a ^^ o)) &&
    (v.testBit (upper o-1) == (b ^^ o)) &&
    ((evolve v 3).testBit 58287 == (a && b)) &&
    (word v 0 58273 == word low 0 58273) &&
    (word v 32 58288 == word (ref (a && b)) 0 58288)

theorem verified : ∀o a b : Bool,check o a b=true := by decide +kernel

theorem normal (o : Bool) : Agree 58287 (start o false (!o)) (tape low) := by
  have h : word (code o false (!o)) 0 58288=word low 0 58288 := by
    cases o <;> decide +kernel
  intro i l
  have v := Fork.same h i l
  rw [Fork.physical _ 0,Fork.physical _ 0,evolve,evolve] at v
  exact v

theorem rest (o a b : Bool) : Agree 58272 (start o a b) (tape low) := by
  have g := verified o a b
  simp only [check,Bool.and_eq_true,beq_iff_eq] at g
  intro i l
  have v := Fork.same g.1.2 i l
  rw [Fork.physical _ 0,Fork.physical _ 0,evolve,evolve] at v
  exact v

theorem returns (o a b : Bool) :
    Agree 58287 (ray (start o a b) 32) (tape (ref (a && b))) := by
  have g := verified o a b
  simp only [check,Bool.and_eq_true,beq_iff_eq] at g
  intro i l
  have v := Fork.same g.2 i l
  rw [Fork.physical _ 0,evolve] at v
  exact v

theorem third (o a b : Bool) : ray (start o a b) 3 58287=(a && b) := by
  have g := verified o a b
  simp only [check,Bool.and_eq_true,beq_iff_eq] at g
  exact (atRay _ 3 58287).trans g.1.1.2

theorem bounds (o : Bool) : 58285≤upper o ∧ upper o≤58286 := by cases o <;> decide

theorem pins (o a b : Bool) (y : Row) :
    send o a b y (upper o)=(a ^^ o) ∧ send o a b y (↑(upper o)-1)=(b ^^ o) := by
  have g := verified o a b
  have h := bounds o
  simp only [check,Bool.and_eq_true,beq_iff_eq] at g
  obtain ⟨u,v⟩ := g.1.1.1
  have f : (↑(upper o)-1:Int)=↑(upper o-1:Nat) := by omega
  rw [f,send,send,if_neg (by omega),if_pos (by omega),if_neg (by omega),if_pos (by omega)]
  simp [start,tape,u,v]

private theorem pinBit (b : Bool) (k n : Nat) (l : n≠k) :
    (b.toNat <<< k).testBit n=false := by
  rw [Nat.testBit_shiftLeft]
  by_cases e : k≤n
  · rw [decide_eq_true e,Bool.true_and]
    have a : b.toNat<2^1 := by cases b <;> decide
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [decide_eq_false e,Bool.false_and]

theorem other (o a b : Bool) (y : Row) (i : Int)
    (l : i≠upper o) (r : i≠↑(upper o)-1) :
    send o a b y i=send o false (!o) y i := by
  have h := bounds o
  simp only [send,start,tape]
  split
  · rfl
  rename_i e
  simp only [code,Nat.testBit_xor,Nat.testBit_or,
    pinBit _ (upper o) i.toNat (by omega),pinBit _ (upper o-1) i.toNat (by omega)]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
