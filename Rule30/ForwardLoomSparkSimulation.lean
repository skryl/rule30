import Rule30.ForwardLoomSparkCrossing

/-! Ordinary positive-time source-step simulation with the fixed
0011 detector. The stationary one-column event is equivalent on the
whole promised family and always occurs one tick earlier. -/
namespace Rule30.ForwardLoom.Spark.Source
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (live state)

variable {n i j : Nat}

theorem clear (h : j≤n+1) (a : live program (input n j) i)
    {t : Nat} (b : t<stamp n (input n j) i) : ¬Prefix.alarm.fires (run (code.row (input n j)) t) := by
  intro f
  have g := (Prefix.fires _).mp f
  have e := (ringsAt n h).mp ⟨_,g⟩
  subst j
  have k : i≤index n := Nat.le_of_not_lt fun l => a _ l (terminal n)
  have r : stamp n (input n (n+1)) i≤ticks n := by
    rw [←terminalStamp]
    rcases Nat.lt_or_eq_of_le k with l|l
    · exact Nat.le_of_lt (increasing n (earlier n h) l)
    rw [l];exact Nat.le_refl _
  have q := (word n h (report n+1)).mpr ⟨rfl,rfl⟩
  exact q.2 _ (by unfold report miss;omega) g

inductive Rel : State → Row → Prop where
  | launch (n j i : Nat) (h : j≤n+1) (a : live program (input n j) i) :
    Rel (state program (input n j) i) (run (code.row (input n j)) (stamp n (input n j) i))

def simulation : Simulation (@CTS.next program) (@CTS.halted program) Prefix.alarm where
  Rel := Rel
  finish := by
    intro s x h z
    cases h with
    | launch n j i f a =>
      obtain ⟨t,g⟩ := (spatial n f).mpr ⟨i,z⟩
      have b : stamp n (input n j) i≤t := Nat.le_of_not_lt fun r => clear f a r g
      refine ⟨t-stamp n (input n j) i,?_⟩
      rwa [←run_add,Nat.add_sub_of_le b]
  advance := by
    intro s x h z
    cases h with
    | launch n j i f a =>
      have d : live program (input n j) (i+1) := by
        intro k l
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with r|r
        · exact a k r
        subst k;exact z
      have g := increasing n d (by omega : i<i+1)
      refine ⟨stamp n (input n j) (i+1)-stamp n (input n j) i,by omega,?_,?_⟩
      · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt g),←Focus.Path.successor]
        exact Rel.launch n j (i+1) f d
      intro k l
      rw [←run_add]
      exact clear f d (by omega)

theorem initialized (h : j≤n+1) :
    simulation.Rel (CTS.initial program (input n j)) (code.row (input n j)) := by
  have a : stamp n (input n j) 0=0 := by
    simp [stamp,Focus.Path.elapsed,state,iterateSource,CTS.initial]
  have u := Rel.launch n j 0 h (by intro _ l;omega)
  rw [a,run] at u
  exact u

end Rule30.ForwardLoom.Spark.Source
