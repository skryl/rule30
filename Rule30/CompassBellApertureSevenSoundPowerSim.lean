import Rule30.CompassBellApertureSevenSoundPowerParse

/-! Positive-duration simulation with a two-site all-tick
detector. The source predicate is ordinary empty-tape halting. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open Rotor.Front.Pair.Compass.Queue
open SparseTag (Bits)

theorem clear (w : Bits) {i : Nat} (a : Live w i) {t : Nat} (b : t<start w i) :
    ¬Two.alarm.fires (run (code.row w) t) := by
  intro g
  have h := (verdict w).1.mp ⟨t,g⟩
  have l : i≤trial w := Nat.le_of_not_lt fun u => a _ u (terminal h).1
  have r : start w i≤time w := by
    rw [←stopTime h]
    rcases Nat.lt_or_eq_of_le l with e|e
    · exact Nat.le_of_lt (increasing w (liveTo w) e)
    rw [e];exact Nat.le_refl _
  have z := direct w h
  exact z.2.2.earlier _ (by omega) g

inductive Rel : State → Row → Prop where
  | launch (w : Bits) (i : Nat) (a : Live w i) :
      Rel (source w i) (run (code.row w) (start w i))

def sim : Simulation (@CTS.next program) (@CTS.halted program) Two.alarm where
  Rel := Rel
  finish := by
    intro s x r z
    cases r with
    | launch w i a =>
      obtain ⟨t,g⟩ := (sound w).1.mpr ⟨i,z⟩
      have b : start w i≤t := Nat.le_of_not_lt fun d => clear w a d g
      refine ⟨t-start w i,?_⟩
      rwa [←run_add,Nat.add_sub_of_le b]
  advance := by
    intro s x r z
    cases r with
    | launch w i a =>
      have d : Live w (i+1) := by
        intro k l
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with g|g
        · exact a k g
        subst k;exact z
      have g := increasing w d (by omega : i<i+1)
      refine ⟨start w (i+1)-start w i,by omega,?_,?_⟩
      · have e : CTS.next (source w i)=source w (i+1) :=
          (Flare.Focus.Path.successor ..).symm
        rw [e,←run_add,Nat.add_sub_of_le (Nat.le_of_lt g)]
        exact Rel.launch w (i+1) d
      intro k l
      rw [←run_add]
      exact clear w d (by omega)

theorem initialized (w : Bits) :
    sim.Rel (CTS.initial program (raw w)) (wire.row (raw w)) := by
  have a : start w 0=0 := by
    simp [start,Flare.Focus.Path.elapsed,Flare.Focus.Path.state,iterateSource,CTS.initial]
  have u := Rel.launch w 0 (by intro _ l;omega)
  rw [a,run] at u
  rw [literal]
  exact u

end Rule30.Watched.Control.Seven.Edge.Sound.Population
