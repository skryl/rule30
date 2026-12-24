import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeDeep

/-! A fixed 105-tick boundary history. Pack two bits per tick,
the western site first. The certified finite input is a light cone
from a single all-zero choice of the five operands. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Deep
open Plan.Packed (join_left join_right bit update update_bit)

def reference := High.pins false false false false false

def ribbon (z : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Plan.Packed.join 1 2 z (ribbon (update 1 z) n)

def covers (x : Row) (z n : Nat) :=
  ∀i : Nat,i<2*n → z.testBit i=x (↑i+1)

private theorem follow {x : Row} {z n : Nat} (h : covers x z (n+1)) :
    covers (east x 1) (update 1 z) n := by
  intro i l
  have e := update_bit (L:=1) (i:=i) (j:=0) z
  simp only [bit,Nat.one_mul,Nat.add_zero] at e
  rw [e,h _ (by omega),h _ (by omega),h _ (by omega),stepEast,zero]
  congr 2 <;> omega

theorem sound {x : Row} {z n : Nat} (h : covers x z n)
    (t : Nat) (l : t<n) (j : Nat) (b : j<2) :
    (ribbon z n).testBit (2*t+j)=east x t (↑j+1) := by
  induction t generalizing x z n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have a := join_left (L:=1) (j:=0) (x:=z) (y:=ribbon (update 1 z) n) (by decide) b
      simp only [bit,Nat.one_mul,Nat.add_zero] at a
      rw [ribbon,Nat.mul_zero,Nat.zero_add,a,h j (by omega),zero]
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      have a := join_right (L:=1) (j:=0) (x:=z) (y:=ribbon (update 1 z) n)
        (n:=2) (i:=2*(t+1)+j) (by omega)
      simp only [bit,Nat.one_mul,Nat.add_zero] at a
      rw [ribbon,a,show 2*(t+1)+j-2=2*t+j by omega,ih (follow h) (by omega),
        add,Nat.add_comm 1]

def word := 0xd8d8cc00d8d8d8cd66e598db036c3333330cd8d8d663598d6635

def trace (t : Nat) := (word.testBit (2*t),word.testBit (2*t+1))

private def cone := 0x28a59fa4a84e15e778cb5cd52bd8f9565e197865e1

private theorem initialCone : covers (shift reference (-58)) cone 105 := by
  have g : ∀i : Fin 210,cone.testBit i.val=shift reference (-58) (↑i.val+1) :=
    by decide +kernel
  exact fun i l => g ⟨i,l⟩

theorem verify : ribbon cone 105=word := by decide +kernel

theorem referenceLine (t : Nat) (l : t<105) : line reference 58 t=trace t := by
  have a := sound initialCone t l 0 (by decide)
  have b := sound initialCone t l 1 (by decide)
  rw [verify,Nat.add_zero,east,translate,shift,shift] at a
  rw [verify,east,translate,shift,shift] at b
  rw [line,pair,slice,slice,trace,a,b]
  congr 2 <;> omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Deep
