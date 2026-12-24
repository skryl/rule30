import Rule30.CouplerStripeBankForkPhysical
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkHugeAddress

/-! Three literal inputs. The third is independent. It has no influence on the first two rays, even after the loss of R at the near register. -/
namespace Rule30.WriteChain.Bank.Gate
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open ForkCheck
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def pins (q r s : Bool) : Row := fun i => if i=122 then s else Window.pins q r i

def bits (q r s : Bool) : Nat := Window.bits q r + 2^121*s.toNat

def answer (q r s : Bool) : Bool := r && (q ^^ s)

def test (q r s : Bool) (x : Nat) : Bool :=
  (blocks x 8 == x) && (prefixOf (blocks x 4) == prefixOf x) &&
  (x.testBit 29 == q) && (x.testBit 117 == (!q || r)) &&
  (lastBit x == !answer q r s) && (lastBit (blocks x 4) == answer q r s)

def pair (q r : Bool) (x y : Nat) : Bool :=
  test q r false x && test q r true y && (prefixOf x == prefixOf y)

def computedPair (q r : Bool) : Bool :=
  pair q r (blocks (bits q r false) 77500) (blocks (bits q r true) 77500)

theorem finishPair (q r : Bool) (x y : Nat)
    (a : blocks (bits q r false) 77500=x) (b : blocks (bits q r true) 77500=y)
    (c : pair q r x y=true) : computedPair q r=true := by
  rw [computedPair,a,b,c]

theorem literal (q r s : Bool) :
    pins q r s 30=q ∧ pins q r s 118=r ∧ pins q r s 122=s :=
  ⟨(Window.literalPins q r).1,(Window.literalPins q r).2.1,by rw [pins,if_pos rfl]⟩

theorem independent (q r s a b c : Bool) (i : Int) (u : i≠30) (v : i≠118) (w : i≠122) :
    pins q r s i=pins a b c i := by
  rw [pins,pins,if_neg w,if_neg w,Window.free q r a b i u v]

theorem west (q r s : Bool) : tail (pins q r s) := by
  intro j l
  rw [pins,if_neg (by omega),Window.pins,if_pos l]

theorem load (q r s : Bool) : holds (pins q r s) 0 (bits q r s) := by
  have b : ∀a b c : Bool,∀j : Fin 122,
      (bits a b c).testBit j.val=pins a b c (↑j.val+1) := by decide +kernel
  have h : ∀a b c : Bool,bits a b c<2^122 := by decide +kernel
  intro i _
  rw [show ray (pins q r s) 0=pins q r s by funext j;simp [ray,Rule30.run]]
  by_cases a : i<122
  · exact b q r s ⟨i,a⟩
  have u : bits q r s<2^i := Nat.lt_of_lt_of_le (h q r s) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow u,pins,if_neg (by omega),Window.pins,
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem localErase (s : Bool) (u : Nat) (l : 45≤u) :
    Agree 118 (ray (pins false false s) u) (ray (pins false true s) u) := by
  have near (r : Bool) : Agree 118 (pins false r s) (Window.pins false r) := by
    intro j h
    rw [pins,if_neg (by omega)]
  intro i k
  rw [(near false).after _ i k,(near true).after _ i k]
  have g := Window.erased (u-45) i k
  rwa [Nat.add_sub_of_le l] at g

end Rule30.WriteChain.Bank.Gate
