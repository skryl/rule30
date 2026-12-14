import Rule30.WatchHeadRefundChoice

/-!
The allocation launch reads the complement of the old occupancy
bitmap. On every visited nonzero slot the physical crossing writes
the complement of the final occupancy bit, including a literal one
for each slot that will be available again.
-/
namespace Rule30.HeadRefund
open HeadSlots (State free train readSlot writeSlot hits visits)
open HeadRates (shift)
open HeadContact (Train Stops Clear)
open Ruler (frame)

variable {x : Row} {r n i : Nat} {s : State}

theorem Valid.each (h : Valid n s) (k : Nat) :
    Valid n (visit s k) ∧ (visit s k).phase=s.phase+k := by
  induction k with
  | zero => exact ⟨h,rfl⟩
  | succ k ih =>
    rw [visit,ih.1.clock,ih.2]
    exact ⟨ih.1.advance,rfl⟩

theorem Valid.active (h : Valid n s) (e : s.gap=0) (i : Nat) :
    (turn s).slots.testBit i=if i=free s.slots then true else s.slots.testBit i := by
  rw [(h.issue e).2.1,HeadSlots.allocated]

theorem Valid.final (h : Valid n s) (e : s.gap=0) (i : Nat) :
    (turn (turn s)).slots.testBit i=
      (if 0<i ∧ i≤free s.slots then !s.slots.testBit i else s.slots.testBit i) := by
  have l := h.state.limit
  have a := (h.issue e).2.2.1
  rw [h.advance.release (by omega),a,h.active e]
  by_cases g : i=free s.slots
  · rw [g,if_neg (by omega),if_pos rfl,if_pos (by omega),(HeadSlots.first _).1]
    rfl
  rw [if_neg g]
  by_cases f : 0<i ∧ i≤free s.slots
  · rw [if_pos f,if_pos (by omega),(HeadSlots.first _).2 i (by omega)];rfl
  rw [if_neg f,if_neg (by omega)]

theorem Machine.scan (h : Machine x r n s) (e : s.gap=0) :
    let y := frame (shift x r) 46
    let j := free s.slots
    hits n y j ∧ (∀ i,visits n y i ↔ i≤j) ∧
    (∀ i,0<i → i≤j →
      readSlot n y i=(!s.slots.testBit i) ∧
      writeSlot n y i=(!(turn (turn s)).slots.testBit i)) ∧
    (∀ i,j<i → (turn s).slots.testBit i=s.slots.testBit i ∧
      (turn (turn s)).slots.testBit i=s.slots.testBit i) := by
  obtain ⟨_,_,_,a,b,c⟩ := h.row.lookup e
  refine ⟨a,b,?_,?_⟩
  · intro i hi lo
    rw [h.valid.final e,if_pos ⟨hi,lo⟩,Bool.not_not]
    exact c _ lo
  intro i g
  rw [h.valid.active e,h.valid.final e,if_neg (by omega),if_neg (by omega)]
  exact ⟨rfl,rfl⟩

theorem oneRay (n : Nat) : (train n).distance 1=7 ∧ (train n).ray 1=26 := by
  let x := (train n).phase 2
  have h := (train n).stop 1 0
  have a := HeadSlots.display n 2
  have c : Clear x 33 7 := by
    intro i l r
    by_cases e : i=27
    · rw [e];exact a.1
    exact (HeadSlots.panel n 2).1.1 i (by omega) r
  have k : Stops x 33 7 := by
    refine (HeadContact.stops_iff (show x 33=true from (train n).pulse 2) (by decide)).2 ⟨c,?_⟩
    exact a.2.2.1
  have z := Stops.unique (by have := ((train n).bounds 1).1;omega) (by decide) h k
  rw [Train.ray,z]
  exact ⟨rfl,rfl⟩

theorem reallocate (s : State) (l : i<free s.slots) :
    free (s.slots+2^i)=i := by
  obtain ⟨m,h⟩ := HeadSlots.index s.slots
  obtain ⟨d,v⟩ := Nat.exists_eq_add_of_le (show i+1≤free s.slots from l)
  rw [v,Nat.pow_add,Nat.pow_succ, Nat.mul_assoc,Nat.mul_assoc] at h
  have p : s.slots+2^i+1=2^i*(2*(2^d*(2*m+1))+1) := by
    rw [Nat.mul_succ (2^i)]
    omega
  rw [free,p,HeadSlots.least]

end Rule30.HeadRefund
