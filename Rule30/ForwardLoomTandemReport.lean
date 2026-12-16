import Rule30.ForwardLoomTandemSignal

namespace Rule30.ForwardLoom.Tandem
open Seam

theorem exact (b c : Bool) (w : Word) :
    Halts CTS.next marked (source b c w) ↔ doubleLow (code.row (b::c::w)) := by
  rw [installed,runIff (combined _ _ _),←conditional,
    show (trial b c).b=b by cases b <;> cases c <;> rfl,
    show (trial b c).c=c by cases b <;> cases c <;> rfl]

variable {b c : Bool} {w : Word} {i : Nat}

theorem hit (g : verdict b c w=some i) :
    let n := whereAt (sourceWord b c w) i
    First (source b c w) n ∧ firstGap (input b c w) (dateAt i) ∧
    flag (run (input b c w) (dateAt i))=issued (after (source b c w) n) := by
  have k := (firstMark ((semantic b c w).trans g)).2
  have f : verdict (trial b c).b (trial b c).c w=some i := by
    cases b <;> cases c <;> exact g
  have h := present (s:=trial b c) f
  refine ⟨k,(combined b c w).loud h.1,?_⟩
  rw [dateAt,run_add,(combined _ _ _).eq,h.2]
  exact Eq.symm k.1

theorem neverInput (g : verdict b c w=none) :
    Safe (source b c w) ∧ ¬doubleLow (input b c w) := by
  have f : verdict (trial b c).b (trial b c).c w=none := by
    cases b <;> cases c <;> exact g
  exact ⟨noMark ((semantic b c w).trans g),(combined b c w).quiet (absent (s:=trial b c) f)⟩

theorem atContact (w : Word) : firstGap (input true true w) 526 :=
  (hit (b:=true) (c:=true) (w:=w) (i:=3) rfl).2.1

theorem clear (b c : Bool) (w : Word) (h : (b && c)=false) :
    Recall.Travel (input b c w) 640 (writer (trial b c) w) := by
  exact (combined _ _ _).join (go _ _ (by cases b <;> cases c <;> exact h))

end Rule30.ForwardLoom.Tandem
