import Rule30.ForwardLoomGridDistinct

/-! Positive-time source simulation for the ordinary one-row
detector. On these inputs the stationary rhythm breaks precisely
one tick before that detector first fires. -/
namespace Rule30.ForwardLoom.Grid
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (live state)
open Spark.Source (program State)

variable {n i j k : Nat}

theorem quiet (h : i≤n) (l : j≤n) (a : live program (input n i j) k)
    {t : Nat} (b : t<stamp n i j k) : ¬Prefix.alarm.fires (run (code.row (input n i j)) t) := by
  intro f
  have g := (Prefix.fires _).mp f
  have e := (ringsAt n h l).mp ⟨_,g⟩
  subst j
  have d : k≤index n i := Nat.le_of_not_lt fun v => a _ v (terminal n h)
  have r : stamp n i i k≤ticks n i := by
    rw [←terminalStamp n h]
    rcases Nat.lt_or_eq_of_le d with v|v
    · exact Nat.le_of_lt (increasing n (earlier n h h) v)
    rw [v];exact Nat.le_refl _
  have q := (word n h h (report n i+1)).mpr ⟨rfl,rfl⟩
  exact q.2 _ (by unfold report Spark.miss;omega) g

inductive Rel : State → Row → Prop where
  | launch (n i j k : Nat) (h : i≤n) (l : j≤n) (a : live program (input n i j) k) :
    Rel (state program (input n i j) k) (run (code.row (input n i j)) (stamp n i j k))

def simulation : Simulation (@CTS.next program) (@CTS.halted program) Prefix.alarm where
  Rel := Rel
  finish := by
    intro s x h z
    cases h with
    | launch n i j k f l a =>
      obtain ⟨t,g⟩ := (spatial n f l).mpr ⟨k,z⟩
      have b : stamp n i j k≤t := Nat.le_of_not_lt fun r => quiet f l a r g
      refine ⟨t-stamp n i j k,?_⟩
      rwa [←run_add,Nat.add_sub_of_le b]
  advance := by
    intro s x h z
    cases h with
    | launch n i j k f l a =>
      have d : live program (input n i j) (k+1) := by
        intro r u
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with b|b
        · exact a r b
        subst r;exact z
      have g := increasing n d (by omega : k<k+1)
      refine ⟨stamp n i j (k+1)-stamp n i j k,by omega,?_,?_⟩
      · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt g),←Focus.Path.successor]
        exact Rel.launch n i j (k+1) f l d
      intro r u
      rw [←run_add]
      exact quiet f l d (by omega)

theorem initialized (h : i≤n) (l : j≤n) :
    simulation.Rel (CTS.initial program (input n i j)) (code.row (input n i j)) := by
  have a : stamp n i j 0=0 := by
    simp [stamp,Focus.Path.elapsed,state,iterateSource,CTS.initial]
  have u := Rel.launch n i j 0 h l (by intro _ b;omega)
  rw [a,run] at u
  exact u

end Rule30.ForwardLoom.Grid
