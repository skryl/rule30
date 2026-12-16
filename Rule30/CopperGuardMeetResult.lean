import Rule30.CopperGuardMeetEdit

/-!
The source transitions last four ordinary ticks per Binary strobe.
The alarm fires on the exact first empty tick or stays silent forever.
This is a restricted family with only two inputs.
-/
namespace Rule30.Copper.GuardMeet
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (successor live)
open Queue.Binary (State parse)
open Pad (detector)

def Rel (s : CTS.Config program) (x : Row) :=
  ∃ b i, (b=true ∨ i≤5) ∧ s=current b i ∧ x=run (start b) (time b i)

theorem before {i : Nat} (a : i≤5) : time false i≤604 := by
  rw [←drained]
  apply Nat.mul_le_mul_left
  rcases Nat.eq_or_lt_of_le a with rfl | l
  · exact Nat.le_refl _
  exact Nat.le_of_lt (Queue.Binary.earlier (loaded false) rfl active l)

theorem continuing {b : Bool} {i : Nat} (g : b=true ∨ i≤5)
    (h : ¬CTS.halted (current b i)) : b=true ∨ i+1≤5 := by
  cases b
  · have n : i≠5 := by rintro rfl;exact h empty
    simp at g;omega
  exact Or.inl rfl

def simulation : Simulation (@CTS.next program) CTS.halted detector where
  Rel := Rel
  finish := by
    rintro _ _ ⟨b,i,g,rfl,rfl⟩ h
    cases b
    · have e : i=5 := by
        have l : ¬i<5 := fun e => active i e h
        simp at g;omega
      rw [e,drained]
      refine ⟨0,?_⟩
      rw [run]
      exact firstReport.1
    exact False.elim (stays i h)
  advance := by
    rintro _ _ ⟨b,i,g,rfl,rfl⟩ h
    have e := continuing g h
    obtain ⟨_,_,k,p,_,u,_⟩ := advance b i (lives _ _ e)
    have m : time b i+4*k=time b (i+1) := by unfold time;rw [←Nat.mul_add,u]
    refine ⟨4*k,by omega,⟨b,i+1,e,?_,?_⟩,?_⟩
    · rw [current,successor]
    · rw [←run_add,m]
    intro j l v
    rw [←run_add] at v
    cases b
    · have z := before (i:=i+1) (by simp at e;omega)
      exact firstReport.2 _ (by omega) v
    exact never _ v

theorem begins (b : Bool) :
    simulation.Rel (first b) (encoding.row (input b)) := by
  refine ⟨b,0,Or.inr (by decide),rfl,?_⟩
  rw [installed,time,(common b).1,Nat.mul_zero]
  rfl

theorem correct (b : Bool) :
    Halts CTS.next CTS.halted (first b) ↔ detector.eventually (encoding.row (input b)) :=
  simulation.correct (begins b)

theorem result (b : Bool) :
    let c := sender b
    let x := encoding.row (input b)
    time b 3=444 ∧ (current b 3).tape=[b,true] ∧
    State c (current b 3) 111 ∧ parse c 4 (c.row 111) 3 [b,true]=true ∧
    x pin=b ∧ run x 444 31=b ∧
    (detector.eventually x ↔ Halts CTS.next CTS.halted (first b)) ∧
    (detector.fires (run x 604) ↔ b=false) ∧
    (∀ t<604, ¬detector.fires (run x t)) ∧
    (b=true → ∀ t, ¬detector.fires (run x t)) := by
  refine ⟨meet b,generated b,(command b).1,(command b).2.1,?_,?_,(correct b).symm,?_,?_,?_⟩
  · rw [installed,start,if_pos rfl]
  · rw [installed,polarity]
  · rw [installed]
    cases b
    · exact iff_of_true firstReport.1 rfl
    exact iff_of_false (never _) (by decide)
  · rw [installed]
    cases b
    · exact firstReport.2
    exact fun t _ => never t
  rintro rfl
  rw [installed]
  exact never

end Rule30.Copper.GuardMeet
