import Rule30.MovingReelNeedleRow

/-!
The caller of `reload` supplies a new initial row for each pass.
The word is obtained from pins alone. Neither a source transition
nor a branch test is used to construct that next word.
-/
namespace Rule30.MovingReel.Needle
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (iter_next)
open Spool (output)

variable {m : Nat} (p : Fin m → Two.Instr (Fin m))

def reload (w : List (Glyph (Fin m))) :=
  (output (alphabet m) (row p w) (budget w.length)).filterMap id

def reaches (w : List (Glyph (Fin m))) :=
  ∃n,let v := iterateSource (reload p) w n
     v≠[] ∧ Spool.accepts (alphabet m) (row p v)

variable (s : Two.Config (Fin m))

theorem fresh (h : ¬Two.stopped p s) :
    reload p (word s)=word (Two.step p s) := by
  rw [reload,successor p s h (Nat.le_refl _)]
  simp [Function.comp_def]

theorem cleared (h : Two.stopped p s) : reload p (word s)=[] := by
  rw [reload,ended p s h (Nat.le_refl _)];rfl

theorem exhausted : reload p []=[] := by rw [reload,scheduled p (Nat.le_refl _)];rfl

theorem present : word s≠[] := by simp [word]

theorem matched (n : Nat) :
    iterateSource (reload p) (word s) n=[] ∨
    iterateSource (reload p) (word s) n=word (iterateSource (Two.step p) s n) := by
  induction n with
  | zero => exact .inr rfl
  | succ n ih =>
    rw [iter_next,iter_next (Two.step p)]
    rcases ih with h|h
    · exact .inl (by rw [h,exhausted])
    rw [h]
    by_cases e : Two.stopped p (iterateSource (Two.step p) s n)
    · exact .inl (cleared p _ e)
    exact .inr (fresh p _ e)

theorem supplied : reaches p (word s) ↔ Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rintro ⟨n,h,a⟩
    have g := (matched p s n).resolve_left h
    rw [g,accepts] at a
    exact ⟨n,a⟩
  rintro ⟨n,a⟩
  induction n generalizing s with
  | zero => exact ⟨0,present s,(accepts p s).mpr a⟩
  | succ n ih =>
    by_cases z : Two.stopped p s
    · exact ⟨0,present s,(accepts p s).mpr z⟩
    rw [iterateSource] at a
    obtain ⟨k,l,h⟩ := ih _ a
    refine ⟨k+1,?_⟩
    rw [iterateSource,fresh p s z]
    exact ⟨l,h⟩

theorem fixed :
    reaches Universal.program (word (Universal.initial p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (supplied Universal.program (Universal.initial p s)).trans (Universal.fixed p s)

end Rule30.MovingReel.Needle
