import Rule30.TwoSixValveRotorRead

/-!
At the common instruction dates 0, 6, 7, 8 in each complete
lap, the current row carries the exact configuration. A halt
is reported on entry. The moving alarm is quiet throughout
each preceding instruction interval.
-/
namespace Rule30.Two.Six.Valve.Rotor
open Ruler (frame)

def phase (n : Nat) :=
  if n%4=0 then 0 else if n%4=1 then 6 else if n%4=2 then 7 else 8

def date (w n : Nat) := atTime w (n/4) (phase n)
def Running (x y n : Nat) := Live x y ∨ n≤2

variable {x y w n t : Nat} {u : Row}

theorem later (w n : Nat) : date w n<date w (n+1) := by
  have l := enough w
  unfold date atTime phase
  by_cases g : (n+1)/4=n/4
  · rw [g]
    repeat' first | omega | split
  rw [show (n+1)/4=n/4+1 by omega,Nat.mul_succ]
  repeat' first | omega | split

theorem next (g : Running x y n) (active : ¬Two.stopped program (state x y n)) :
    Running x y (n+1) := by
  by_cases h : Live x y
  · exact Or.inl h
  have l := g.resolve_left h
  apply Or.inr
  by_cases e : n=2
  · subst n
    rw [state,iterateSource,testX,iterateSource,testY,iterateSource,stop] at active
    unfold Live at h;omega
  omega

theorem current (g : Running x y n) :
    Checkpoint (phase n) ∧ (phase n=8 → Live x y) ∧
    state x y n=shown (phase n) x y := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : 4≤n
    · have a : Live x y := g.resolve_right (by omega)
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le l
      have f : phase n=phase k := by unfold phase;rw [show n%4=k%4 by omega]
      rw [f,e,Nat.add_comm,restart a]
      exact ih k (by omega) (Or.inl a)
    have r : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
    rcases r with rfl|rfl|rfl|rfl
    · exact ⟨Or.inl rfl,fun f => False.elim (by contradiction),(opening x y).symm⟩
    · refine ⟨Or.inr (Or.inl rfl),fun f => False.elim (by contradiction),?_⟩
      change Two.step program (start x y)=shown 6 x y
      rw [testX,test]
    · refine ⟨Or.inr (Or.inr (Or.inl rfl)),fun f => False.elim (by contradiction),?_⟩
      change Two.step program (Two.step program (start x y))=shown 7 x y
      rw [testX,testY,charge]
    have a := g.resolve_right (by decide)
    refine ⟨Or.inr (Or.inr (Or.inr rfl)),fun _ => a,?_⟩
    change Two.step program (Two.step program (Two.step program (start x y)))=shown 8 x y
    rw [testX,testY,raiseX a,raised]

theorem Installed.snapshot (h : Installed u x y w) (g : Running x y n) :
    Shows (frame u (date w n)) (phase n) (state x y n) := by
  obtain ⟨a,b,c⟩ := current g
  rw [date,atTime,Ruler.add,c]
  exact (h.lap _).shows a b

theorem Installed.quiet (h : Installed u x y w) (g : Running x y n) (l : t<date w n) :
    ¬detector.fires (frame u t) := by
  intro r
  have e := (h.head.alarm t).mp r
  simp only [positive,decide_eq_true_eq,decide_eq_false_iff_not] at e
  have a := g.resolve_left (fun f => e.2.1 (f e.1))
  unfold date atTime phase at l
  rw [show n/4=0 by omega,Nat.mul_zero] at l
  repeat' first | omega | split at l

theorem Installed.finish (h : Installed u x y w) (g : Running x y n) :
    detector.fires (frame u (date w n)) ↔ Two.stopped program (state x y n) := by
  rw [h.head.alarm]
  simp only [positive,decide_eq_true_eq,decide_eq_false_iff_not]
  by_cases a : Live x y
  · exact iff_of_false (fun r => r.2.1 (a r.1)) (live a n)
  have b := g.resolve_left a
  have l : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases l with rfl|rfl|rfl
  · exact iff_of_false (fun f => by have := f.2.2;contradiction)
      (by decide : Instr.decX (1 : Fin 6) 2≠.halt)
  · rw [state,iterateSource,testX,iterateSource]
    exact iff_of_false (fun f => by exact (by decide : (6:Nat)≠7) f.2.2)
      (by cases x <;> simp [Two.stopped,first,program,positive])
  rw [state,iterateSource,testX,iterateSource,testY,iterateSource,stop]
  change 0<x ∧ ¬0<y ∧ (7:Nat)=7 ↔ _
  omega

theorem correct (x y : Nat) : Halts (Two.step program) (Two.stopped program) (start x y) ↔
    ∃ t, detector.fires (frame (encoder.row (input x y)) t) := by
  rw [physical,(ready x y).head.awake,halts]
  simp [positive]

end Rule30.Two.Six.Valve.Rotor
