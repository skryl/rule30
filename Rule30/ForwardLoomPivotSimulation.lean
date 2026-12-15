import Rule30.ForwardLoomPivotOperands

/-! Positive physical waits for every actual computation step.
The detector is checked throughout those waits. -/
namespace Rule30.ForwardLoom.Pivot
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (live state)
open Spark.Source (program State)
open Cadence (miss)

variable {n i j r : Nat} {s : Bits}

theorem quiet (g : valid n r s) (w : r≤n) (h : j≤r) (a : live program (input n r j s) i)
    {t : Nat} (b : t<stamp n r j s i) : ¬Prefix.alarm.fires (run (code.row (input n r j s)) t) := by
  intro f
  have u := (Prefix.fires _).mp f
  have e := (ringsAt n g w h).mp ⟨_,u⟩
  subst j
  have k : i≤index n := Nat.le_of_not_lt fun l => a _ l (first n g w).1
  have v : stamp n r r s i≤ticks n r (pre s) := by
    rw [←terminalStamp n g w]
    rcases Nat.lt_or_eq_of_le k with l|l
    · exact Nat.le_of_lt (increasing n (earlier n g w h) l)
    rw [l];exact Nat.le_refl _
  have q := (word n g w h (report n r (pre s)+1)).mpr ⟨rfl,rfl⟩
  exact q.2 _ (by unfold report miss;omega) u

inductive Rel : State → Row → Prop where
  | launch (n r j i : Nat) (s : Bits) (g : valid n r s) (w : r≤n) (h : j≤r)
      (a : live program (input n r j s) i) :
    Rel (state program (input n r j s) i) (run (code.row (input n r j s)) (stamp n r j s i))

def simulation : Simulation (@CTS.next program) (@CTS.halted program) Prefix.alarm where
  Rel := Rel
  finish := by
    intro y x h z
    cases h with
    | launch n r j i s g w f a =>
      obtain ⟨t,b⟩ := (spatial n g w f).mpr ⟨i,z⟩
      have l : stamp n r j s i≤t := Nat.le_of_not_lt fun r => quiet g w f a r b
      refine ⟨t-stamp n r j s i,?_⟩
      rwa [←run_add,Nat.add_sub_of_le l]
  advance := by
    intro y x h z
    cases h with
    | launch n r j i s g w f a =>
      have d : live program (input n r j s) (i+1) := by
        intro k l
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with r|r
        · exact a k r
        subst k;exact z
      have u := increasing n d (by omega : i<i+1)
      refine ⟨stamp n r j s (i+1)-stamp n r j s i,by omega,?_,?_⟩
      · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt u),←Focus.Path.successor]
        exact Rel.launch n r j (i+1) s g w f d
      intro k l
      rw [←run_add]
      exact quiet g w f d (by omega)

theorem initialized (g : valid n r s) (w : r≤n) (h : j≤r) :
    simulation.Rel (CTS.initial program (input n r j s)) (code.row (input n r j s)) := by
  have a : stamp n r j s 0=0 := by
    simp [stamp,Focus.Path.elapsed,state,iterateSource,CTS.initial]
  have u := Rel.launch n r j 0 s g w h (by intro _ l;omega)
  rw [a,run] at u
  exact u

end Rule30.ForwardLoom.Pivot
