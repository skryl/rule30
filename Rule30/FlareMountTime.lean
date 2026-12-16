import Rule30.FlareMountRead

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
open CTS (Program Config next halted initial)
set_option Elab.async false
open Fast (Clock raw shape)
open Focus.Path (live state)
open Ruler (frame)

open Binary (elapsed age)
abbrev visit := Focus.Path.live
abbrev tapeAt := Focus.Path.state

/-- Every enabled pulse must correspond to a genuine source
halt within the width budget. -/
def Sound (p q : Program) :=
  ∀ w, persistent q w=false → ∃ j≤allot q w.length, halted (tapeAt p w j)

def Complete (p q : Program) :=
  ∀ w, Halts next halted (initial p w) → persistent q w=false

variable {p q : Program} {w : Word} {j k : Nat}

theorem alignedSound (l : Aligned p) : Sound p p := by
  intro w z
  obtain ⟨t,u,b⟩ := expires (a:=0) (w:=w) (e:=w.length) (n:=p.size) l (by simp) z
  rw [rows,zero] at b
  exact ⟨t,u,b⟩

theorem alignedComplete (l : Aligned p) : Complete p p :=
  fun w => (classification l w).mp

theorem origin (p : Program) (w : Word) : time p w 0=0 := by
  simp [time,elapsed,Focus.Path.state,iterateSource,initial]

theorem sooner (h : visit p w j) (l : k<j) : time p w k<time p w j :=
  Nat.mul_lt_mul_of_pos_left (Binary.earlier (loaded p p w) rfl h l) (Nat.two_pow_pos _)

theorem earliestVisit (e : halted (tapeAt p w k)) :
    ∃ j≤k, visit p w j ∧ halted (tapeAt p w j) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases u : visit p w k
    · exact ⟨k,Nat.le_refl k,u,e⟩
    have s : ∃ j<k, halted (tapeAt p w j) := by
      apply Classical.byContradiction
      exact fun g => u (fun j l b => g ⟨j,l,b⟩)
    obtain ⟨i,v,t⟩ := s
    obtain ⟨j,l,a,b⟩ := ih i v t
    exact ⟨j,by omega,a,b⟩

theorem budgetTime (z : halted (tapeAt p w k)) (l : k≤allot q w.length) :
    time p w k≤572*limit p q w.length := by
  have e : (Focus.Path.state p w k).tape=[] := z
  apply Nat.le_trans _ (stretch p q w.length)
  apply Nat.mul_le_mul_left
  rw [elapsed,e]
  apply Nat.le_trans (Nat.sub_le _ _)
  change 2^k*5≤2^allot q w.length*5
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l)

theorem precedence (g : Sound p q) (h : visit p w j) (z : persistent q w=false) :
    time p w j≤572*limit p q w.length := by
  obtain ⟨t,v,a⟩ := g w z
  obtain ⟨k,l,u,b⟩ := earliestVisit a
  have e := budgetTime (q:=q) b (Nat.le_trans l v)
  have y : j≤k := Nat.le_of_not_lt (fun r => h _ r b)
  rcases Nat.lt_or_eq_of_le y with r|rfl
  · exact Nat.le_trans (Nat.le_of_lt (sooner u r)) e
  exact e

theorem completeVisit (h : visit p w j) (b : ¬halted (tapeAt p w j)) : visit p w (j+1) := by
  intro i l
  by_cases z : i=j
  · subst i;exact b
  exact h i (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
