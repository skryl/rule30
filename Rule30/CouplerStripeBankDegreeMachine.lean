import Rule30.CouplerStripeBankDegreeFree

/-! A finite row on fixed backgrounds. The same family can realize any current assignment at a chosen tick, and the actual two input cells beside each tap implement its change. -/
namespace Rule30.WriteChain.Bank.Degree
open Carrier (Agree ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record)
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def prepare (n : Nat) (w : Word) : Row := fun j =>
  if j<tap n then ray seed (phase 0 n w) j else
  if j=tap n then w n else decide (j=↑(tap n)+1)

theorem start (n : Nat) : loadedRow (prepare n) 0 n := by
  intro w
  rw [installed,show ray (prepare n w) 0=prepare n w by funext j;simp [ray,run]]
  refine ⟨?_,?_,?_⟩
  · intro j l
    exact if_pos (by omega)
  · rw [prepare,if_neg (by omega),if_pos rfl]
  rw [prepare,if_neg (by omega),if_neg (by omega),decide_eq_true rfl]

theorem ends (n : Nat) (w : Word) :
    (∀j : Int,j≤0 → prepare n w j=Carrier.background j) ∧
    ∀j : Int,↑(tap n)+1<j → prepare n w j=false := by
  constructor
  · intro j l
    have a : 1<tap n := inside defect _
    rw [prepare,if_pos (by omega),defect.1.after _ _ l,aligned]
    simp [ray,run]
  intro j l
  rw [prepare,if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

variable {x : Row} {t i n : Nat} {w : Word} {b : Bool}

theorem initialBit (n : Nat) (w : Word) (i : Nat) (l : i≤n) :
    prepare n w (tap i)=w i := by
  have g := start n w
  have a : ray (prepare n w) 0=prepare n w := by funext j;simp [ray,run]
  rw [←a]
  rcases Nat.eq_or_lt_of_le l with rfl|z
  · exact g.2.1
  exact lower g _ z

theorem write (h : installed x t n w b) (l : i≤n) :
    ray x t (↑(tap i)-1)=false ∧ ray x t (↑(tap i)-2)=delta t i 0 1 w ∧
      ray x (t+1) (tap i)=(ray x t (tap i) ^^ delta t i 0 1 w) := by
  have g : ray x t (↑(tap i)-1)=false := by
    rcases Nat.eq_or_lt_of_le l with rfl|z
    · exact below h 0
    obtain ⟨y,yh,e⟩ := Projection.samePrefix h z
    exact (e _ (by omega)).trans (below yh 0)
  have f := elapsed h l 0 1
  simp only [Nat.add_zero] at f
  refine ⟨g,?_,f⟩
  rw [Carrier.advance,g,localRule,Bool.false_or,Bool.xor_comm (ray x t (tap i)),
    Bool.xor_left_inj] at f
  exact f

end Rule30.WriteChain.Bank.Degree
