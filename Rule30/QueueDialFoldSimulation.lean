import Rule30.QueueDialFoldAlarm

/-! The invariant applies at every genuine command. It includes the
actual Binary parse and uses the ordinary empty source tape as stop. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fold
open Compass.Pulse (Word)
open QueueVeto

variable (p : Frontier.Route) (q : Request)

def reads (i : Nat) :=
  let c := clock p q
  let s := current q i
  let t := strobe q i
  Binary.State c s t ∧ Binary.parse c 3 (c.row t) i s.tape=true

theorem parsed (i : Nat) (h : valid q i) : reads p q i := by
  obtain ⟨r,e,l⟩ := Binary.reaches (c:=clock p q) rfl (lives q i h)
  refine ⟨⟨_,r,e,l⟩,?_⟩
  have z := Binary.parsed _ e l i (current q i).tape
  rw [show (Fast.raw Copper.Pad.program).length=3 by decide] at z
  exact z.mpr ⟨rfl,rfl⟩

theorem continueAt (i : Nat) (h : valid q i) (a : ¬CTS.halted (current q i)) :
    valid q (i+1) := by
  cases e : result q
  · have l : i≠k q+1 := by intro r;rw [r] at a;exact a (drain q e)
    rw [valid,e] at h
    simp at h
    exact Or.inr (by omega)
  exact Or.inl e

def Rel (s : CTS.Config Copper.Pad.program) (x : Row) :=
  ∃q i,valid q i ∧ reads p q i ∧ s=current q i ∧ x=run (start p q) (strobe q i)

def simulation : Simulation (@CTS.next Copper.Pad.program) CTS.halted Watched.alarm where
  Rel := Rel p
  finish := by
    rintro _ _ ⟨q,i,l,_,rfl,rfl⟩ h
    cases a : result q
    · have r := within p q i l a
      refine ⟨report p q-strobe q i,?_⟩
      rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt r)]
      exact (firstAlarm p q a).1
    exact False.elim (forever q a i h)
  advance := by
    rintro _ _ ⟨q,i,l,_,rfl,rfl⟩ h
    have a := continueAt q i l h
    obtain ⟨_,_,j,m,_,e,_⟩ := advance p q i (lives q _ a)
    refine ⟨j,m,⟨q,i+1,a,parsed p q _ a,?_,?_⟩,?_⟩
    · exact (Flare.Focus.Path.successor Copper.Pad.program q.v i).symm
    · rw [←run_add,e]
    intro v g z
    rw [←run_add] at z
    cases r : result q
    · have t := within p q _ a r
      exact (firstAlarm p q r).2 _ (by omega) z
    exact silent p q r _ z

theorem begins : (simulation p).Rel (initial q) (start p q) := by
  have h : strobe q 0=0 := Nat.sub_self _
  have l : valid q 0 := Or.inr (by omega)
  exact ⟨q,0,l,parsed p q 0 l,rfl,by rw [h,run]⟩

theorem correct :
    Halts CTS.next CTS.halted (initial q) ↔ Watched.alarm.eventually (start p q) :=
  (simulation p).correct (begins p q)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fold
