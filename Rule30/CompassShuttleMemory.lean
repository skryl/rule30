import Rule30.CompassShuttleSeparate

/-!
The cursor still stores information. Once the observer performs the
same search through the entire surviving word, every prefix of a
given length has the identical future moving row. Any deterministic
completion from that row and an extra state needs at least one
distinct state per prefix. This bound includes any saved addresses,
clock readings and elapsed-time information in that extra state.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Shuttle
open Pulse (Word)
open HeadPilot (q)
open Ring (row)

def Completes {M : Type} (j : Nat) (b : Bool) (v : Word)
    (save : Word → M) (finish : M → Row → Row) : Prop :=
  ∀ u : Word, ∃ a, Find (row j (u++[b])) (j+u.length) a ∧
    finish (save u) (q.after (row j (u++[b])) a)=row j (u++b::v)

theorem needed {M : Type} {j : Nat} {b : Bool} {v : Word}
    {save : Word → M} {finish : M → Row → Row} (h : Completes j b v save finish)
    {u w : Word} (a : u.length=w.length) (e : save u=save w) : u=w := by
  obtain ⟨_,p,g⟩ := h u
  obtain ⟨_,r,f⟩ := h w
  rw [sameEnding p,e,a,←sameEnding r,f] at g
  exact List.append_cancel_right (distinct g.symm)

def bits (n : Nat) (i : Fin (2^n)) : Word :=
  List.ofFn fun k : Fin n => i.val.testBit k.val

theorem allWords (n : Nat) {i j : Fin (2^n)} (e : bits n i=bits n j) : i=j := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases l : k<n
  · have a := congrArg (fun w : Word => w[k]?) e
    dsimp only at a
    rw [List.getElem?_eq_getElem (by simpa [bits] using l),
      List.getElem?_eq_getElem (by simpa [bits] using l)] at a
    simpa [bits] using a
  have v := Nat.pow_le_pow_right (by decide : 0<2) (show n≤k by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le i.isLt v),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le j.isLt v)]

theorem memory {M : Type} {j : Nat} {b : Bool} {v : Word}
    {save : Word → M} {finish : M → Row → Row} (h : Completes j b v save finish)
    (n : Nat) : ∃ f : Fin (2^n) → M, ∀ i k, f i=f k → i=k := by
  refine ⟨fun i => save (bits n i),?_⟩
  intro i k e
  exact allWords n (needed h (by simp [bits]) e)

end Rule30.Rotor.Front.Pair.Compass.Shuttle
