import Rule30.ForwardLoomTandemResume

namespace Rule30.ForwardLoom.Tandem
open Seam

def delay (i : Nat) := if i=3 then 0 else 114+date (i-4)
def dateAt (i : Nat) := 526+delay i

variable {s : Trial} {w : Word} {i : Nat}

theorem present (h : verdict s.b s.c w=some i) :
    firstGap (result s w) (delay i) ∧ flag (run (result s w) (delay i))=[true,true] := by
  rw [verdict,←Trial.hit,←Trial.phase] at h
  by_cases e : s.hit=true
  · rw [if_pos e,Option.some.injEq] at h
    subst i
    exact alert _ e
  have g := Bool.eq_false_iff.mpr e
  rw [if_neg e] at h
  rcases f : Seam.first s.phase w with _|j
  · rw [f] at h;contradiction
  rw [f] at h
  change some (4+j)=some i at h
  rw [←Option.some.inj h]
  have t : delay (4+j)=114+date j := by
    rw [delay,if_neg (by omega),show 4+j-4=j by omega]
  have a := later g f
  rw [t]
  exact ⟨(go s w g).loud a.1,by rw [run_add,(go _ _ g).eq];exact a.2.2⟩

theorem absent (h : verdict s.b s.c w=none) :
    ¬doubleLow (result s w) := by
  rw [verdict,←Trial.hit,←Trial.phase] at h
  by_cases e : s.hit=true
  · rw [if_pos e] at h;contradiction
  have g := Bool.eq_false_iff.mpr e
  rw [if_neg e] at h
  rcases f : Seam.first s.phase w with _|j
  · exact (go s w g).quiet (never g f).1
  rw [f] at h;contradiction

theorem conditional (s : Trial) (w : Word) :
    Halts CTS.next marked (source s.b s.c w) ↔ doubleLow (result s w) := by
  rw [markedIff]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨_,(present (s:=s) h).1.1⟩
  intro g
  cases e : verdict s.b s.c w with
  | none => exact False.elim (absent (s:=s) e g)
  | some i => exact ⟨i,rfl⟩

theorem runIff {X Y : Row} {t : Nat} (h : Recall.Travel X t Y) : doubleLow X ↔ doubleLow Y := by
  constructor
  · intro g
    exact Classical.byContradiction fun e => h.quiet e g
  rintro ⟨i,e⟩
  exact ⟨t+i,(h.after _).mp e⟩

end Rule30.ForwardLoom.Tandem
