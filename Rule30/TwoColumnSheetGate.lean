import Rule30.TwoColumnSheetFront

/-!
Fix the two transfer loops of Six.transfer, leaving label four
completely programmable. Each return to it is a debit, a halt
or evidence of a permanent loop.
-/
namespace Rule30.Two.Column.Path.Six.Gate
open Reach
open First (atStep)
open Ray (Table State Label)
variable {p : Table 5} {x y n h : Nat} {s : State 5}

structure Fixed (p : Table 5) : Prop where
  a : p 0=.incX 1
  b : p 1=.decY 0 4
  c : p 2=.incY 3
  d : p 3=.decX 2 1
  halt : p 5=.halt

theorem literal : Fixed transfer := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem entered (u : atStep p s h) (g : ¬stopped p s) :
    ∃ k, h=k+1 ∧ atStep p (step p s) k := by
  cases h with
  | zero => exact False.elim (g u.1)
  | succ h => exact ⟨h,rfl,u.1,fun j l => u.2 (j+1) (by omega)⟩

theorem paid (v : Fixed p) (u : atStep p ⟨1,x,y⟩ h) :
    ∃ k, h=k+2*y+1 ∧ atStep p ⟨4,x+y,0⟩ k := by
  induction y generalizing x h with
  | zero =>
    obtain ⟨k,rfl,g⟩ := entered u (by simp [stopped,v.b])
    exact ⟨k,by omega,by simpa [step,v.b] using g⟩
  | succ y ih =>
    obtain ⟨k,rfl,g⟩ := entered u (by simp [stopped,v.b])
    simp only [step,v.b,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] at g
    obtain ⟨i,rfl,f⟩ := entered g (by simp [stopped,v.a])
    simp only [step,v.a] at f
    obtain ⟨j,t,r⟩ := ih f
    exact ⟨j,by omega,by rwa [show x+(y+1)=x+1+y by omega]⟩

theorem spent (v : Fixed p) (u : atStep p ⟨3,x,y⟩ h) :
    ∃ k, h=k+2*x+2*(x+y)+2 ∧ atStep p ⟨4,x+y,0⟩ k := by
  induction x generalizing y h with
  | zero =>
    obtain ⟨k,rfl,g⟩ := entered u (by simp [stopped,v.d])
    simp only [step,v.d,if_true] at g
    obtain ⟨i,t,f⟩ := paid v g
    exact ⟨i,by omega,f⟩
  | succ x ih =>
    obtain ⟨k,rfl,g⟩ := entered u (by simp [stopped,v.d])
    simp only [step,v.d,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] at g
    obtain ⟨i,rfl,f⟩ := entered g (by simp [stopped,v.c])
    simp only [step,v.c] at f
    obtain ⟨j,t,r⟩ := ih f
    exact ⟨j,by omega,by rwa [show x+1+y=x+(y+1) by omega]⟩

theorem cases6 (i : Label 5) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 :=
  (by decide : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5) i

theorem finish (v : Fixed p) (g : p 4≠.halt) (u : atStep p s (h+1)) :
    ∃ t, t=stateAt p s h ∧ t.pc=4 ∧ (step p t).pc=5 := by
  let t := stateAt p s h
  have z : p t.pc≠.halt := u.2 _ (by omega : h<h+1)
  have f : p (step p t).pc=.halt := by
    change p (step p (stateAt p s h)).pc=.halt
    rw [← Height.last];exact u.1
  have y : (step p t).pc=5 := by
    rcases cases6 (step p t).pc with e|e|e|e|e|e <;>
      simp [e,v.a,v.b,v.c,v.d,v.halt,g] at f ⊢
  refine ⟨t,rfl,?_,y⟩
  rcases cases6 t.pc with e|e|e|e|e|e
  all_goals by_cases x : t.x=0 <;> by_cases r : t.y=0 <;>
    simp [step,e,v.a,v.b,v.c,v.d,v.halt,x,r] at z y ⊢

end Rule30.Two.Column.Path.Six.Gate
