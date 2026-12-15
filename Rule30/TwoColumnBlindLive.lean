import Rule30.TwoColumnBlindClock
import Rule30.TwoColumnRouteSharp

/-!
A late first halt requires both live increments and both live
two-way tests. Each of those four instructions must avoid HALT
on every exit. A final jump into HALT needs a fifth running label.
-/
namespace Rule30.Two.Column.Path.Blind
open Reach
open Ray (Table Label State)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {h b : Nat}

def terminal (p : Table m) := ∀ q j, p q=.incY j → p j=.halt

theorem erase (f : terminal p) (a : First.atStep p s h) :
    First.atStep (Height.erase p) s h := by
  have stop (v : State m) : stopped (Height.erase p) v ↔ stopped p v := by
    cases g : p v.pc <;> simp [stopped,Height.erase,g]
  induction h generalizing s with
  | zero =>
    exact ⟨(stop _).mpr a.1,fun _ e => by omega⟩
  | succ h ih =>
    have n : First.atStep p (step p s) h := ⟨a.1,fun i e => a.2 (i+1) (by omega)⟩
    refine Route.previous (fun g => a.2 0 (by omega) ((stop _).mp g)) ?_
    cases g : p s.pc with
    | incY j =>
      have k : stopped p (step p s) := by simp [stopped,step,g,f _ _ g]
      have z : h=0 := by
        by_cases u : h=0
        · exact u
        exact False.elim (n.2 0 (by omega) k)
      subst h
      refine ⟨(stop (step (Height.erase p) s)).mpr ?_,fun _ e => by omega⟩
      by_cases u : s.y=0 <;> simp [stopped,step,Height.erase,g,u,f _ _ g]
    | _ =>
      rw [show step (Height.erase p) s=step p s by simp [step,Height.erase,g]]
      exact ih n

def deadline (m b : Nat) := max (Height.stages m b) (stages m b)

theorem raiseY (a : First.atStep p s h) (v : covers s b) (u : deadline m b≤h) :
    ∃ q j, p q=.incY j ∧ p j≠.halt := by
  apply Classical.byContradiction
  intro g
  have f : terminal p := by
    intro q j e
    exact Classical.byContradiction (fun k => g ⟨q,j,e,k⟩)
  have t := Height.early (Or.inl (Height.monotone p)) v (erase f a)
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_max_left _ _) u) t

theorem splitX (a : First.atStep p s h) (v : covers s b) (u : deadline m b≤h) :
    ∃ q i j, p q=.decX i j ∧ i≠j ∧ p i≠.halt ∧ p j≠.halt := by
  apply Classical.byContradiction
  intro g
  have f : blind p := by
    intro q i j d
    by_cases e : i=j
    · exact Or.inl e
    by_cases t : p i=.halt
    · exact Or.inr (Or.inl t)
    exact Or.inr (Or.inr (Classical.byContradiction (fun k => g ⟨q,i,j,d,e,t,k⟩)))
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_max_right _ _) u) (clock f v a)

def live (p : Table m) (q : Label m) :=
  p q≠.halt ∧ ∀ s : State m, s.pc=q → ¬stopped p (step p s)

theorem liveY (a : First.atStep p s h) (v : covers s b) (u : deadline m b≤h) :
    ∃ q j, p q=.incY j ∧ live p q := by
  obtain ⟨q,j,e,k⟩ := raiseY a v u
  exact ⟨q,j,e,by simp [e],fun _ w => by simp [stopped,step,w,e,k]⟩

theorem liveX (a : First.atStep p s h) (v : covers s b) (u : deadline m b≤h) :
    ∃ q i j, p q=.decX i j ∧ i≠j ∧ live p q := by
  obtain ⟨q,i,j,e,t,l,r⟩ := splitX a v u
  refine ⟨q,i,j,e,t,by simp [e],?_⟩
  intro c w
  by_cases z : c.x=0 <;> simp [stopped,step,w,e,l,r,z]

theorem from_swap {q : Label m} (g : live (swapped p) q) : live p q := by
  have on (s : State m) : stopped (swapped p) (exchange s) ↔ stopped p s := by
    cases e : p s.pc <;> simp [stopped,exchange,swapped,e]
  constructor
  · intro t
    exact g.1 ((on ⟨q,0,0⟩).mpr t)
  intro v w t
  exact g.2 (exchange v) w (by rw [Route.commutes];exact (on _).mpr t)

end Rule30.Two.Column.Path.Blind
