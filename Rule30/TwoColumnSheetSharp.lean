import Rule30.TwoColumnSheetDebit

/-!
At fixed capacity the programmable gate has an exact shared
deadline. The default command is already a worst case.
-/
namespace Rule30.Two.Column.Path.Six.Gate
open Reach
open First (atStep)
open Ray (Table State Label)
variable {p : Table 5} {x y n h : Nat} {s : State 5}


theorem stop (v : Fixed p) {q : Label 5} (g : p 4=.decX q 5)
    (u : atStep p ⟨4,0,0⟩ h) : h=1 := by
  apply same u
  refine Route.previous (by simp [stopped,g]) ?_
  simp [atStep,stopped,iterateSource,step,g,v.halt]

theorem bound (v : Fixed p) (x : 0<n) (u : atStep p ⟨4,n,0⟩ h) :
    h≤duration n := by
  induction n generalizing h with
  | zero => omega
  | succ n ih =>
    by_cases l : 1<h
    · obtain ⟨q,k,g,_,r,t⟩ := reduce v u l
      have e : k≤duration n := by
        cases n with
        | zero => rw [stop v g t];exact Nat.le_refl _
        | succ n => exact ih (by omega) t
      simp only [duration,Nat.succ_mul,Nat.mul_succ] at e ⊢
      omega
    unfold duration
    omega

theorem latest (v : Fixed p) (u : atStep p ⟨0,x,y⟩ h) : h≤date x y := by
  obtain ⟨k,f,w⟩ := entered u (by simp [stopped,v.a])
  simp only [step,v.a] at w
  obtain ⟨i,t,a⟩ := paid v w
  have g := bound v (by omega : 0<x+1+y) a
  rw [show x+1+y=x+y+1 by omega] at g
  unfold date
  omega

def limit (b : Nat) := date (b-1) (b-1)+1

theorem maximum {b : Nat} (v : Fixed p) (a : x<b) (c : y<b)
    (u : atStep p ⟨0,x,y⟩ h) : h<limit b := by
  have d := latest v u
  unfold limit
  by_cases e : x+y<b-1+(b-1)
  · have := ordered e;omega
  rw [show x=b-1 by omega,show y=b-1 by omega] at d
  omega

theorem sharp {b k : Nat} (g : 0<b) :
    (∀ p : Table 5, Fixed p → ∀ x y, x<b → y<b →
      ∀ h, atStep p ⟨0,x,y⟩ h → h<k) ↔ limit b≤k := by
  constructor
  · intro v
    exact v _ literal _ _ (by omega : b-1<b) (by omega : b-1<b) _ (timed _ _)
  intro e p a x y f d h u
  exact Nat.lt_of_lt_of_le (maximum a f d u) e

def program (op : Instr (Label 5)) : Table 5 := fun q =>
  if q=4 then op else transfer q

theorem fixed (op : Instr (Label 5)) : Fixed (program op) := ⟨rfl,rfl,rfl,rfl,rfl⟩

def free (q : Label 5) := decide (q=4)

theorem only (v : Fixed p) (q : Label 5) (g : free q=false) : p q=transfer q := by
  rcases cases6 q with e|e|e|e|e|e <;> subst q
  · exact v.a
  · exact v.b
  · exact v.c
  · exact v.d
  · contradiction
  exact v.halt

theorem shape (v : Fixed p) (b h : Nat) :
    Sheet.jobs p free 0 b h=Sheet.jobs transfer free 0 b h :=
  Sheet.shared (only v) _ _ _

theorem twenty_seven : limit 2=27 := by decide

end Rule30.Two.Column.Path.Six.Gate
