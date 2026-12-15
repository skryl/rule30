import Rule30.CompassBellCrestSplitMarker

/-!
A live installation cannot evolve into any other installation.
Once the size marker has moved far enough, the detector has
already fired or the zero site has locked high forever.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Input
open Watched (alarm)

variable {a b : Input} {i j t u : Nat}

theorem startsLow (a : Input) : a.row 0=false := by
  have g := enough a.h a.n
  have e := centerWindow (opening a.h a.m)
    (t:=0) (b:=deadline a.h a.n) (fun _ l => by omega) (by omega)
  exact e

theorem apart (p : ∀ v<t,¬alarm.fires (run a.row v)) (e : run a.row t=b.row) :
    t=0 ∧ a=b := by
  have d := (marker a).moves t
  rw [e] at d
  have y := d.unique (marker b)
  have g : a.h=b.h := by
    rcases Nat.lt_trichotomy a.h b.h with l|l|l
    · have z := higher l
      have w : deadline a.h a.n<t := by
        have := a.right
        unfold deadline limit distance at *;omega
      have r : a.n≤a.m := by
        apply Nat.le_of_not_gt;intro f
        exact p _ (by unfold deadline distance at *;omega) (Split.first _ _ _ f).1
      have x : run a.row t 0=true := closed a.h a.m a.n _ r (Nat.le_of_lt w) 0
      rw [e,startsLow] at x
      contradiction
    · exact l
    have := higher l;omega
  rw [g] at y
  have k : t=0 := by omega
  subst t
  exact ⟨rfl,recover g e⟩

private theorem retract (p : ∀ v<t,¬alarm.fires (run a.row v))
    (e : run a.row t=run b.row u) (l : u≤t) : a=b ∧ t=u := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm,run_add] at e
  have z := (marker a).moves d
  have f := z.moves u
  rw [e] at f
  have y := f.unique ((marker b).moves u)
  rw [show (↑(endAt a.h):Int)+↑d=↑(endAt b.h) by omega] at z
  have g := Relay.back z (marker b) e
  obtain ⟨k,r⟩ := apart (fun v l => p _ (by omega)) g
  exact ⟨r,by omega⟩

theorem unique (p : ∀ v<t,¬alarm.fires (run a.row v)) (q : ∀ v<u,¬alarm.fires (run b.row v))
    (e : run a.row t=run b.row u) : a=b ∧ t=u := by
  rcases Nat.le_total u t with l|l
  · exact retract p e l
  obtain ⟨x,y⟩ := retract q e.symm l
  exact ⟨x.symm,y.symm⟩

theorem identified (p : a.Ready i) (q : b.Ready j) (e : a.scene i=b.scene j) :
    a=b ∧ i=j := by
  obtain ⟨x,y⟩ := unique (fun _ => prior p) (fun _ => prior q) e
  subst b
  refine ⟨rfl,?_⟩
  rcases Nat.lt_trichotomy i j with l|l|l
  · have := a.strict l;omega
  · exact l
  have := a.strict l;omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Input
