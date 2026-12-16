import Rule30.ForwardLoomTreadleReturn

/-! The unedited sensor has a period. Lowering the one live
stored bit causes exactly one missing high in this infinite
trace, then leaves all subsequent levels unchanged. -/
namespace Rule30.ForwardLoom.Treadle
open HiddenTile.Holly.Home.Nine

variable {x y : Row}

theorem Changed.miss (g : Changed x) (h : Primed y) :
    run x 198030 sensor=false ∧ run y 198030 sensor=true := by
  have a := Ready.level g 0 1 (by decide) (by decide)
  have b := Ready.level h 0 1 (by decide) (by decide)
  refine ⟨a.mpr ⟨(once 0).mpr rfl,by decide +kernel⟩,?_⟩
  cases l : run y 198030 sensor with
  | true => rfl
  | false =>
    have u := (b.mp l).1
    rw [always] at u
    exact False.elim (Bool.false_ne_true u)

theorem Changed.loss (g : Changed x) (h : Primed y) (t : Nat) :
    run x t sensor≠run y t sensor ↔ t=198030 := by
  constructor
  · intro a
    apply Decidable.byContradiction
    intro l
    apply a
    apply Aligned.trace g h
    intro k d
    have p := activeAt bad alt 0 k
    have q := activeAt good alt 0 k
    unfold label at p q
    rw [p,q]
    constructor
    · rintro ⟨n,_,u,r⟩
      exfalso
      have z : dated bad alt 0 (anchor k) := ⟨n,Nat.zero_le n,u,congrArg anchor r⟩
      have e := (date _).mp z
      apply l
      rw [d,show period*k+1438=anchor k+486 by unfold anchor;rw [Nat.add_assoc],e]
    rintro ⟨n,_,u,_⟩
    rw [always] at u
    exact False.elim (Bool.false_ne_true u)
  rintro rfl
  rw [(g.miss h).1,(g.miss h).2]
  decide

theorem Changed.merge (g : Changed x) (h : Primed y) (i : HiddenTile.Holly.Phase) :
    shows (run x 356323) i ↔ shows (run y 356323) i := by
  have a := Aligned.stored g (29*1) i
  have b := Aligned.stored h (29*1) i
  have p := arrive bad alt 0 1
  have q := arrive good alt 0 1
  unfold label at p q
  rw [p] at a
  rw [q] at b
  have e : station (history bad alt 1)=station (history good alt 1) := by decide +kernel
  rw [e] at a
  exact a.trans b.symm

theorem Contact.pins (g : Contact x) :
    x 7=true ∧ (!x 4)=true ∧ run x 147444 7=true ∧ (!run x 184305 4)=false ∧
    lower x 7=false ∧ (!(lower x) 4)=true ∧ run (lower x) 147444 7=true ∧
    (!run (lower x) 184305 4)=true := by
  have a := Ready.entrance g.1 0
  have b := Ready.write g.1 0
  have c := Ready.entrance g.change 0
  have d := Ready.write g.change 0
  exact ⟨a.1,a.2.1,b.1,b.2.1,c.1,c.2.1,d.1,d.2.1⟩

def trial (x : Row) (n t : Nat) :=
  if t<visit n then run x t else run (lower (run x (visit n))) (t-visit n)

theorem trial_after (x : Row) (n t : Nat) (l : visit n≤t) :
    trial x n t=run (lower (run x (visit n))) (t-visit n) :=
  if_neg (by omega)

theorem Cold.loss (g : Cold x) (n t : Nat) :
    trial x n t sensor≠run x t sensor ↔ t=visit n+198030 := by
  by_cases l : t<visit n
  · rw [trial,if_pos l]
    simp [show t≠visit n+198030 by omega]
  have h := g.contact n
  have e : run x t=run (run x (visit n)) (t-visit n) := by
    rw [←run_add,Nat.add_sub_of_le (by omega)]
  rw [trial_after _ _ _ (by omega),e,h.change.loss h.1]
  omega

theorem Cold.spatial (g : Cold x) (n t : Nat) :
    detector.fires (trial x n t) ↔ t=visit n+197544 := by
  by_cases l : t<visit n
  · rw [trial,if_pos l]
    simp [(g.silent t).2,show t≠visit n+197544 by omega]
  rw [trial_after _ _ _ (by omega),((g.contact n).change.exact _).2]
  omega

def vertical (z : Nat → Row) (t : Nat) := ∀u,u<4096 → z (t+u) sensor=beat 0 u

theorem Cold.vertical (g : Cold x) (n t : Nat) :
    Treadle.vertical (trial x n) t ↔ t=visit n+197544 := by
  by_cases l : t<visit n
  · have e : ¬Treadle.vertical (trial x n) t := by
      intro h
      apply (g.silent t).1
      intro u a
      have z : trial x n (t+u) sensor=run x (t+u) sensor :=
        Decidable.byContradiction fun l' => by
          have := (g.loss n (t+u)).mp l'
          omega
      exact z.symm.trans (h u a)
    simp [e,show t≠visit n+197544 by omega]
  have e : Treadle.vertical (trial x n) t ↔ found (lower (run x (visit n))) (t-visit n) := by
    unfold Treadle.vertical found
    have a (u : Nat) : trial x n (t+u)=run (lower (run x (visit n))) (t-visit n+u) := by
      rw [trial_after _ _ _ (by omega),show t+u-visit n=t-visit n+u by omega]
    simp only [a]
  rw [e,((g.contact n).change.exact _).1]
  omega

end Rule30.ForwardLoom.Treadle
