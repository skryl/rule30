import Rule30.PentaTollEastStrikeGridFifoInspect

/-! Once the original symbols have all passed the packet, the present
finite eastern strip carries the full word and the exact unbounded
multiplicity. It continues to do so after the controller has stopped. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Inspect
open Uniform (atSlot)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 650

def Strip (x y : Row) (k : Nat) := ∀i : Int,454724≤i → i≤(8:Int)+↑(524288*k:Nat) → x i=y i

variable {x y : Row} {k j n : Nat} {w v : List Bool}

theorem bound (x : Row) (k n : Nat) : length x k n≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [length];split <;> omega

theorem Strip.slotEq (h : Strip x y k) (l : j<k) (i : Int) (a : -69564≤i) (b : i≤8) :
    slot x k j i=slot y k j i := by
  rw [slot,slot,if_pos (by omega),if_pos (by omega)]
  apply Ledger.width (by omega) _ (by omega)
  exact fun r lo hi => h r (by omega) hi

theorem Strip.lengthEq (h : Strip x y k) (a : n≤k) : length x k n=length y k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have l := bound y k n
    rw [length,length,ih (by omega),
      localMark (x:=slot x k (length y k n))
        (fun i lo hi => h.slotEq (by omega) i lo (by omega))]

theorem Strip.same (h : Strip x y k) : original x k k=original y k k := by
  apply List.ext_getElem
  · rw [original,original,List.length_ofFn,List.length_ofFn,h.lengthEq (Nat.le_refl k)]
  intro i a b
  unfold original at *
  rw [List.length_ofFn] at a
  rw [List.getElem_ofFn,List.getElem_ofFn]
  exact h.slotEq (Nat.lt_of_lt_of_le a (bound x k k)) _ (by decide) (by decide)

theorem retained (e : w.length≤k) (h : Strip x (atSlot w k) k) :
    original x k k=w ∧ generated x k=Cyclic.tape w k := by
  have a := h.same
  rw [found,List.take_of_length_le e] at a
  exact ⟨a,by rw [generated,a]⟩

theorem distinct (e : w.length≤k) (f : v.length≤k) (u : w≠v) :
    ¬Strip (atSlot w k) (atSlot v k) k := by
  intro h
  have a := h.same
  rw [found,found,List.take_of_length_le e,List.take_of_length_le f] at a
  exact u a

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Inspect
