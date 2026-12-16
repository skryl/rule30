import Rule30.CopperGuardBankEdit

/-!
One invariant per installed truth table. It requires an actual
parsed moving state at each simulated step. The alarm is the
same two cells in absolute coordinates for all tables.
-/
namespace Rule30.Copper.GuardBank
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (successor)
open Watched (alarm)

def Rel (t : Word) (s : CTS.Config (program t)) (z : Row) :=
  ∃ x b y i, t=x++b::y ∧ (b=true ∨ i≤stop t y) ∧ reads t x i ∧
    s=current t x i ∧ z=run (start t (input x)) (time t x i)

variable {t x y : Word} {b : Bool}

theorem continuing (e : t=x++b::y) {i : Nat} (g : b=true ∨ i≤stop t y)
    (h : ¬CTS.halted (current t x i)) : b=true ∨ i+1≤stop t y := by
  cases b
  · have a : i≠stop t y := by rintro rfl;exact h (empty e)
    simp at g;omega
  exact Or.inl rfl

def simulation (t : Word) : Simulation (@CTS.next (program t)) CTS.halted alarm where
  Rel := Rel t
  finish := by
    rintro _ _ ⟨x,b,y,i,e,g,_,rfl,rfl⟩ h
    cases b
    · have u : i=stop t y := by
        have l : ¬i<stop t y := fun j => active e i j h
        simp at g;omega
      rw [u]
      refine ⟨due t-time t x (stop t y),?_⟩
      rw [←run_add,Nat.add_sub_of_le (timely e)]
      exact (firstReport e).1
    exact False.elim (stays e i h)
  advance := by
    rintro _ _ ⟨x,b,y,i,e,g,_,rfl,rfl⟩ h
    have a := continuing e g h
    obtain ⟨_,k,p,_,u,_⟩ := advance e i a
    have m : time t x i+period t*k=time t x (i+1) := by unfold time;rw [←Nat.mul_add,u]
    refine ⟨period t*k,Nat.mul_pos (Nat.two_pow_pos _) p,⟨x,b,y,i+1,e,a,genuine e _ a,?_,?_⟩,?_⟩
    · rw [current,successor]
    · rw [←run_add,m]
    intro j l v
    rw [←run_add] at v
    cases b
    · have z := short e (i:=i+1) (by simp at a;omega)
      exact (firstReport e).2 _ (by omega) v
    exact never e _ v

theorem zero (t x : Word) : time t x 0=0 := by
  change period t*(Queue.Binary.age 0 (input x)-Queue.Binary.age 0 (input x))=0
  rw [Nat.sub_self,Nat.mul_zero]

theorem begins (e : t=x++b::y) :
    (simulation t).Rel (CTS.initial (program t) (input x)) ((encoding t).row (input x)) := by
  have g : b=true ∨ 0≤stop t y := Or.inr (Nat.zero_le _)
  refine ⟨x,b,y,0,e,g,genuine e _ g,rfl,?_⟩
  rw [row e,zero]
  rfl

theorem correct (e : t=x++b::y) :
    Halts CTS.next CTS.halted (CTS.initial (program t) (input x)) ↔
      alarm.eventually ((encoding t).row (input x)) := (simulation t).correct (begins e)

end Rule30.Copper.GuardBank
