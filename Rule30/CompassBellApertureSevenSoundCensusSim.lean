import Rule30.CompassBellApertureSevenSoundCensusAlarm

/-! Positive-duration simulation with a two-site all-tick
detector. The source predicate is ordinary empty-tape halting. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Census
open Rotor.Front.Pair.Compass.Queue
open SparseTag (Bits)

theorem safeUntil (v : Bits) (b : Bool) {i : Nat} (a : Live v b i) {t : Nat} (l₀ : t<start v b i) :
    ¬Two.alarm.fires (run (code.row (b::v)) t) := by
  intro g
  have h := (verdict v b).1.mp ⟨t,g⟩
  have l : i≤index v.length := Nat.le_of_not_lt fun u => a _ u (accepted v b h).1
  have r : start v b i≤time v := by
    rw [←stopTime v b h]
    rcases Nat.lt_or_eq_of_le l with e|e
    · exact Nat.le_of_lt (increasing v b (liveTo v b) e)
    rw [e];exact Nat.le_refl _
  have z := direct v b h
  have q := delayed v
  exact z.2.2.earlier _ (by omega) g

inductive Rel : State → Row → Prop where
  | launch (v : Bits) (b : Bool) (i : Nat) (a : Live v b i) :
      Rel (source v b i) (run (code.row (b::v)) (start v b i))

def sim : Simulation (@CTS.next program) (@CTS.halted program) Two.alarm where
  Rel := Rel
  finish := by
    intro s x r z
    cases r with
    | launch v b i a =>
      obtain ⟨t,g⟩ := (sound v b).1.mpr ⟨i,z⟩
      have d₀ : start v b i≤t := Nat.le_of_not_lt fun d => safeUntil v b a d g
      refine ⟨t-start v b i,?_⟩
      rwa [←run_add,Nat.add_sub_of_le d₀]
  advance := by
    intro s x r z
    cases r with
    | launch v b i a =>
      have d : Live v b (i+1) := by
        intro k l
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with g|g
        · exact a k g
        subst k;exact z
      have g := increasing v b d (by omega : i<i+1)
      refine ⟨start v b (i+1)-start v b i,by omega,?_,?_⟩
      · have e : CTS.next (source v b i)=source v b (i+1) :=
          (Flare.Focus.Path.successor ..).symm
        rw [e,←run_add,Nat.add_sub_of_le (Nat.le_of_lt g)]
        exact Rel.launch v b (i+1) d
      intro k l
      rw [←run_add]
      exact safeUntil v b d (by omega)

theorem initialized (v : Bits) (b : Bool) :
    sim.Rel (CTS.initial program (raw v b)) (code.row (b::v)) := by
  have a : start v b 0=0 := by
    simp [start,Flare.Focus.Path.elapsed,Flare.Focus.Path.state,iterateSource,CTS.initial]
  have u := Rel.launch v b 0 (by intro _ l;omega)
  rw [a,run] at u
  exact u

end Rule30.Watched.Control.Seven.Edge.Sound.Census
