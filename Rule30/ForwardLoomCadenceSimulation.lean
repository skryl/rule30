import Rule30.ForwardLoomCadenceCrossing

/-! Positive physical waits for every actual computation step.
The detector is checked throughout those waits. -/
namespace Rule30.ForwardLoom.Cadence
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (live state)
open Spark.Source (program State)

variable {n i j : Nat} {s : Flags}

theorem quiet (g : valid n s) (h : j≤n+1) (a : live program (input n j s) i)
    {t : Nat} (b : t<stamp n j s i) : ¬Prefix.alarm.fires (run (code.row (input n j s)) t) := by
  intro f
  have u := (Prefix.fires _).mp f
  have e := (ringsAt n g h).mp ⟨_,u⟩
  subst j
  have k : i≤index n := Nat.le_of_not_lt fun l => a _ l (first n g).1
  have r : stamp n (n+1) s i≤ticks n (pad s) := by
    rw [←terminalStamp n g]
    rcases Nat.lt_or_eq_of_le k with l|l
    · exact Nat.le_of_lt (increasing n g (earlier n g h) l)
    rw [l];exact Nat.le_refl _
  have q := (word n g h (report n (pad s)+1)).mpr ⟨rfl,rfl⟩
  exact q.2 _ (by unfold report miss;omega) u

inductive Rel : State → Row → Prop where
  | launch (n j i : Nat) (s : Flags) (g : valid n s) (h : j≤n+1)
      (a : live program (input n j s) i) :
    Rel (state program (input n j s) i) (run (code.row (input n j s)) (stamp n j s i))

def simulation : Simulation (@CTS.next program) (@CTS.halted program) Prefix.alarm where
  Rel := Rel
  finish := by
    intro y x h z
    cases h with
    | launch n j i s g f a =>
      obtain ⟨t,b⟩ := (spatial n g f).mpr ⟨i,z⟩
      have l : stamp n j s i≤t := Nat.le_of_not_lt fun r => quiet g f a r b
      refine ⟨t-stamp n j s i,?_⟩
      rwa [←run_add,Nat.add_sub_of_le l]
  advance := by
    intro y x h z
    cases h with
    | launch n j i s g f a =>
      have d : live program (input n j s) (i+1) := by
        intro k l
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with r|r
        · exact a k r
        subst k;exact z
      have u := increasing n g d (by omega : i<i+1)
      refine ⟨stamp n j s (i+1)-stamp n j s i,by omega,?_,?_⟩
      · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt u),←Focus.Path.successor]
        exact Rel.launch n j (i+1) s g f d
      intro k l
      rw [←run_add]
      exact quiet g f d (by omega)

theorem initialized (g : valid n s) (h : j≤n+1) :
    simulation.Rel (CTS.initial program (input n j s)) (code.row (input n j s)) := by
  have a : stamp n j s 0=0 := by
    simp [stamp,Focus.Path.elapsed,state,iterateSource,CTS.initial]
  have u := Rel.launch n j 0 s g h (by intro _ l;omega)
  rw [a,run] at u
  exact u

end Rule30.ForwardLoom.Cadence
