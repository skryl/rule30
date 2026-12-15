import Rule30.HiddenTileIvyQueue

/-! A syntactic guard on an arbitrary cyclic program ensures
that every representable initial tape stays representable.
Two-bit writes are allowed immediately after an empty rule. -/
namespace Rule30.HiddenTile.Ivy.Fifo
open Twig (input)
open CTS (Program)

def Guarded (p : Program) :=
  ∀k,fits (table p k) ∧ ((table p k).length=2 → 0<k ∧ table p (k-1)=[])

variable {p : Program} {w a : Word} {k : Nat}

theorem fits.tail (g : fits w) : fits w.tail := by
  rcases (classify w).mp g with rfl|rfl|rfl|rfl <;> rfl

theorem fits.short (g : fits w) : w.tail.length≤1 := by
  rcases (classify w).mp g with rfl|rfl|rfl|rfl <;> decide

theorem takeOne.empty (w : Word) : takeOne [] w=w.tail := by
  cases w with
  | nil => rfl
  | cons b u => cases b <;> simp [takeOne]

theorem fits.next (g : fits w) (h : fits a) (l : a.length=2 → w.length≤1) :
    fits (takeOne a w) := by
  rcases (classify w).mp g with rfl|rfl|rfl|rfl <;>
    rcases (classify a).mp h with rfl|rfl|rfl|rfl <;>
    first | rfl | exact False.elim ((by decide : ¬2≤1) (l rfl))

theorem Guarded.all (s : Guarded p) (g : fits w) : Fits p w := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => exact g
    | succ k =>
      rw [tick]
      apply (ih k (by omega)).next (s k).1
      intro h
      obtain ⟨l,e⟩ := (s k).2 h
      cases k with
      | zero => omega
      | succ k =>
        rw [show k+1-1=k by omega] at e
        rw [tick,e,takeOne.empty]
        exact (ih k (by omega)).short

theorem Guarded.realized (s : Guarded p) :
    ∃e : Encoding,∀w,fits w →
      (∀k,read (run (e.row w)) k=line p w k) ∧
      ((∃t,emptyAt (run (e.row w)) 0 t) ↔ Halts CTS.next CTS.halted (CTS.initial p w)) := by
  obtain ⟨e,_,a⟩ := installation p
  exact ⟨e,fun w h => a w (s.all h)⟩

end Rule30.HiddenTile.Ivy.Fifo
