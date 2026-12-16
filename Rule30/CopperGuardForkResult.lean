import Rule30.CopperGuardForkRuntime

/-!
What the fixed alarm certifies, and the exact remaining gap.
It is sound on all inputs and complete on the dispatch halt or
a forever-live continuation. A later empty tape is missed.
-/
namespace Rule30.Copper.GuardFork
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program Config halted)
open Queue.Flare.Focus.Path (state live successor)
open Watched (alarm)

def complete (p : Program) (w : Word) (b : Bool) :=
  b=false ∨ ¬Halts CTS.next halted (CTS.initial p w)

theorem sound (p : Program) (w : Word) (b : Bool) :
    alarm.eventually (initial p w b) → Halts CTS.next halted (start p w b) := by
  rw [alarmIff,stops]
  exact Or.inl

theorem criterion (p : Program) (w : Word) (b : Bool) :
    (alarm.eventually (initial p w b) ↔ Halts CTS.next halted (start p w b)) ↔
      complete p w b := by
  rw [alarmIff,stops,complete]
  cases b <;> simp

def Rel (p : Program) (s : Config (program p)) (z : Row) :=
  ∃ w b i, complete p w b ∧ (b=true ∨ i≤stop p w) ∧
    (socket p w).reads (input p w b) i ∧
    s=current p w b i ∧ z=run (initial p w b) (whenAt p w b i)

theorem normal {p : Program} {w : Word} {b : Bool} (a : complete p w b) (i : Nat)
    (e : b=true ∨ i≤stop p w) : live (program p) (input p w b) i := by
  cases b
  · exact fun j h => low p w j (by simp at e;omega)
  have h : ¬Halts CTS.next halted (start p w true) :=
    fun v => (a.resolve_left (by decide)) ((later p w).mp v)
  exact fun j _ u => h ⟨j,u⟩

def simulation (p : Program) : Simulation (@CTS.next (program p)) CTS.halted alarm where
  Rel := Rel p
  finish := by
    rintro _ _ ⟨w,b,i,a,g,_,rfl,rfl⟩ h
    cases b
    · have u : i=stop p w := by
        have l : ¬i<stop p w := fun j => low p w i j h
        simp at g;omega
      rw [u]
      refine ⟨(socket p w).due-whenAt p w false (stop p w),?_⟩
      rw [←run_add,Nat.add_sub_of_le (timely p w)]
      exact (report p w).1
    exact False.elim (normal a (i+1) (Or.inl rfl) i (Nat.lt_succ_self _) h)
  advance := by
    rintro _ _ ⟨w,b,i,a,g,_,rfl,rfl⟩ h
    have e : b=true ∨ i+1≤stop p w := by
      cases b
      · have v : i≠stop p w := by rintro rfl;exact h (empty p w)
        simp at g;omega
      exact Or.inl rfl
    have u := normal a _ e
    have l := (socket p w).earlier _ u (Nat.lt_succ_self i)
    change whenAt p w b i<whenAt p w b (i+1) at l
    refine ⟨whenAt p w b (i+1)-whenAt p w b i,by omega,
      ⟨w,b,i+1,a,e,(socket p w).genuine _ u,?_,?_⟩,?_⟩
    · rw [current,successor]
    · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt l)]
    intro j k d
    rw [←run_add] at d
    cases b
    · have z : whenAt p w false (i+1)≤whenAt p w false (stop p w) := by
        rcases Nat.eq_or_lt_of_le (show i+1≤stop p w by simp at e;omega) with g' | g'
        · rw [g'];exact Nat.le_refl _
        exact Nat.le_of_lt ((socket p w).earlier _ (low p w) g')
      exact (report p w).2 _ (by have := timely p w;omega) d
    exact silent p w _ d

theorem begins {p : Program} {w : Word} {b : Bool} (a : complete p w b) :
    (simulation p).Rel (start p w b) ((encoding p).row (b::w)) := by
  have e : b=true ∨ 0≤stop p w := Or.inr (Nat.zero_le _)
  refine ⟨w,b,0,a,e,(socket p w).genuine _ (normal a _ e),rfl,?_⟩
  have z : whenAt p w b 0=0 := by
    let v := input p w b
    change (socket p w).period*(Queue.Binary.age 0 v-Queue.Binary.age 0 v)=0
    rw [Nat.sub_self,Nat.mul_zero]
  rw [z];rfl

theorem missed (p : Program) :
    Halts CTS.next halted (start p [false] true) ∧
    ¬alarm.eventually (initial p [false] true) := by
  have a : live p [false] 1 := by
    intro i h
    rw [show i=0 by omega];exact List.cons_ne_nil _ _
  have e : halted (state p [false] 1) := rfl
  exact ⟨(later p _).mpr ⟨1,e⟩,(terminal p _ _ a e).2.2⟩

end Rule30.Copper.GuardFork
