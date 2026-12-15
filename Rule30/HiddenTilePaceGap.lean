import Rule30.HiddenTilePaceSlice
import Rule30.Simulation

/-!
The moving seam contains 0010101101010. No window of this width
inside any idle piece or across any idle join contains the same word.
-/
namespace Rule30.HiddenTile.Pace
open Piece

def mark : Nat := 0xad4

theorem header : ∀ i : Fin seam.count, 13≤seam.width i.val ∧
    seam.value i.val%2^13=mark := by decide +kernel

theorem Hot.word {x : Row} {j : Int} {bs : List Piece} (h : Hot x j bs) :
    Strip x j 13 mark := by
  obtain ⟨i,hi,w⟩ := h.2
  exact w.trim (header ⟨i,hi⟩).1 (header ⟨i,hi⟩).2

set_option maxHeartbeats 6000000 in
theorem internal (b : Piece) : ∀ t : Fin 17, ∀ i : Fin (span b),
    i.val+13≤span b → (body b t.val >>> i.val)%2^13≠mark := by
  cases b <;> decide +kernel

set_option maxHeartbeats 8000000 in
theorem boundary (a b : Piece) : ∀ t : Fin 17, ∀ k : Fin 13, 1≤k.val →
    ((2^(span a)*body b t.val+body a (t.val+phase b)) >>> (span a-k.val))%2^13≠mark := by
  cases a <;> cases b <;> decide +kernel

theorem window {x : Row} {j i : Int} {k p : Nat}
    (w : Strip x j k p) (lo : j≤i) (hi : i+13≤j+↑k) (h : Strip x i 13 mark) :
    (p >>> (i-j).toNat)%2^13=mark := by
  have sz : mark%2^13=mark := by decide
  conv => rhs;rw [←sz]
  apply Nat.eq_of_testBit_eq
  intro u
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases l : u<13
  · rw [Nat.testBit_shiftRight,←w _ (by omega),←h _ l,
      show j+↑((i-j).toNat+u)=i+↑u by omega]
  simp [l]

theorem Cold.clear {x : Row} {j : Int} {p : Nat} {bs : List Piece} (h : Cold x j p bs)
    (i : Int) (lo : j-↑(width bs)≤i) (hi : i+13≤j) : ¬Strip x i 13 mark := by
  induction bs generalizing j p with
  | nil => rw [width] at lo;omega
  | cons b bs ih =>
    rw [width] at lo
    rw [Cold] at h
    by_cases right : j-↑(span b)≤i
    · intro hit
      have z := window h.1 right (by omega) hit
      have e := internal b ⟨p%17,by omega⟩ ⟨(i-(j-↑(span b))).toNat,by omega⟩
        (by dsimp;omega)
      dsimp only [body] at e z
      rw [Nat.mod_mod] at e
      exact e z
    by_cases left : i+13≤j-↑(span b)
    · exact ih h.2 (by omega) left
    intro hit
    cases bs with
    | nil => rw [width] at lo;omega
    | cons a rest =>
      rw [Cold] at h
      have m : 13≤span a := by cases a <;> decide
      have n : 13≤span b := by cases b <;> decide
      let k := (j-↑(span b)-i).toNat
      have z := window (join h.2.1 h.1 (parts _ _).1) (by omega) (by omega) hit
      have e := boundary a b ⟨p%17,by omega⟩ ⟨k,by unfold k;omega⟩ (by dsimp;unfold k;omega)
      dsimp only [body] at e z
      rw [Nat.mod_mod,show (p%17+phase b)%17=(p+phase b)%17 by omega,
        show span a-k=(i-(j-↑(span b)-↑(span a))).toNat by unfold k;omega] at e
      exact e z

end Rule30.HiddenTile.Pace
