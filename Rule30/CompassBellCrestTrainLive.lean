import Rule30.CompassBellCrestTrainClock

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train
open Pulse (Word)
open HiddenTile.Register (detector)

variable {a : Input} {i j : Nat}

theorem live (a : Input) (j : Nat) (l : j<checkAt a.h) : ¬target.marked (atStep a j) := by
  by_cases p : a.hit
  · exact (first p).1 j l
  exact quiet p j

theorem early (e : Ready a j) (p : a.hit) : j≤checkAt a.h :=
  Nat.le_of_not_gt (fun l => e _ l (first p).2)

theorem grows (p : ¬a.hit) (k : Nat) :
    ∃ t≥k,∃ v,Trip (seed a) t (body v) ∧ k<v.length := by
  induction k with
  | zero => obtain ⟨v,b,l⟩ := negative p;exact ⟨_,Nat.zero_le _,v,b,l⟩
  | succ k ih =>
    obtain ⟨t,l,v,b,g⟩ := ih
    exact ⟨_,by rw [bodySize];omega,_,b.join (trip (Grid.growing v)),by rw [growth];omega⟩

theorem active (e : Ready a j) : (atStep a j).tape≠[] := by
  intro f
  by_cases p : a.hit
  · have w := (first p).2.2
    rw [staysEmpty (seed a) j _ f (early e p)] at w
    contradiction
  obtain ⟨t,l,v,r,g⟩ := grows p j
  have w := staysEmpty (seed a) j _ f l
  rw [r.1] at w
  have b := congrArg List.length (show body v=[] from w)
  rw [bodySize,List.length_nil] at b;omega

theorem phaseAt (e : Ready a j) : (atStep a j).phase.val=j%36 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have g : Ready a j := fun i l => e i (by omega)
    have z := active g
    rw [atStep,Grid.advance,CTS.next]
    split
    · next h => exact False.elim (z h)
    change ((atStep a j).phase.val+1)%36=_
    rw [ih g];omega

theorem next (h : Ready a j) (m : ¬target.marked (atStep a j)) :
    Ready a (j+1) := by
  intro i l
  by_cases b : i=j
  · rw [b];exact m
  exact h _ (by omega)

theorem test (e : Ready a j) : target.marked (atStep a j) ↔ j=checkAt a.h ∧ a.hit := by
  constructor
  · intro v
    have p : a.hit := Classical.byContradiction (fun g => quiet g j v)
    exact ⟨Nat.le_antisymm (early e p) (Nat.le_of_not_gt (fun l => live a j l v)),p⟩
  rintro ⟨rfl,p⟩
  exact (first p).2

theorem passes (l : i<a.h) :
    Ready a (visit a i) ∧ (atStep a (visit a i)).phase≠target.mark := by
  have q := prefinal l
  have p : Ready a (visit a i) := fun _ u => live a _ (by unfold checkAt;omega)
  refine ⟨p,?_⟩
  intro h
  have z : (visit a i)%36=15 := (phaseAt p).symm.trans (congrArg Fin.val h)
  rw [aligns l] at z;omega

theorem report (e : Ready a j) :
    detector.fires (step (scene a j)) ↔ target.marked (atStep a j) := by
  have d : tick a.h j+1=time a.h ↔ j=checkAt a.h := by
    rw [←terminal]
    constructor
    · intro g
      rcases Nat.lt_trichotomy j (checkAt a.h) with l|l|l
      · have := strict a.h l;omega
      · exact l
      have := strict a.h l;omega
    rintro rfl;rfl
  rw [scene,←run,exact,test e,d]

theorem prior (e : Ready a j) {t : Nat} (l : t<tick a.h j) :
    ¬detector.fires (run (board a) t) := by
  intro z
  obtain ⟨rfl,p⟩ := (exact a t).mp z
  have q := early e p
  have g := terminal a.h
  rcases Nat.lt_or_eq_of_le q with b|rfl
  · have := strict a.h b;omega
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train
