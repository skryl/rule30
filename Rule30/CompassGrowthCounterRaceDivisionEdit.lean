import Rule30.CompassGrowthCounterRaceDivisionLate

/-!
All future probes can be present during these single-site edits.
At a hot decision, resetting the control or zero site changes the
first-hit time in opposite directions.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division
open Queue.Flare (lit)
open Stop (detector)

def Agree (x y : Row) := ∀ j≥ -22,x j=y j

variable {x y : Row} {t : Nat}

theorem Agree.set (a : Agree x y) (j : Int) (b : Bool) :
    Agree (Growth.replace x j b) (Growth.replace y j b) := by
  intro k l
  rw [Growth.replace,Growth.replace,a k l]

theorem Agree.same (a : Agree x y) (l : t≤20) : lit (run x t) ↔ lit (run y t) := by
  have f (j : Int) (h : -2≤j) : run x t j=run y t j := by
    apply light_cone
    intro k u _
    exact a k (by omega)
  rw [lit,lit,f _ (by decide),f _ (by decide),f _ (by decide),f _ (by decide)]

theorem Agree.first (a : Agree x y) (l : t≤20) (g : Queue.Flare.first y t) :
    Queue.Flare.first x t :=
  ⟨(a.same l).mpr g.1,fun k h v => g.2 _ h ((a.same (by omega)).mp v)⟩

def HotTrial (w : Row) :=
  w 4=true ∧ w 5=true ∧ Queue.Flare.first w 20 ∧
    Queue.Flare.first (Growth.replace w 4 false) 17 ∧
    ∀ t≤20,¬detector.fires (run (Growth.replace w 5 false) t)

theorem Gate.trial {p s m n : Nat} {ns : List Nat} {z : Row} (a : Gate p s m n ns z)
    (e : send (phase n)=true) : HotTrial (run z (tickAt p s n)) := by
  have f := a.roomFor a.bound
  have q : s≤visit p n := by omega
  have g := (a.ready.ideal.contact q).intervene e
  have h := a.ready.pins q (Nat.le_refl n)
  have b : Agree (run z (tickAt p s n)) (run (model p s n z) (visit p n-s)) := by
    intro j l
    exact (a.ready.mount q).above (by unfold tickAt gap finish;omega)
  refine ⟨?_,?_,b.first (by decide) g.1,(b.set _ _).first (by decide) g.2.1,?_⟩
  · exact h.1.trans (by rw [e];simp)
  · exact h.2.1.trans (by simp)
  intro t l u
  exact g.2.2 t l ((Stop.fires _).mpr (((b.set 5 false).same l).mp ((Stop.fires _).mp u)))

theorem late_trial {p s m y k : Nat} {z : Row} (a : Drain p s m y z) (g : FirstHot y k) :
    HotTrial (run z (tickAt p s (contact m y k))) := by
  induction k generalizing s m y z with
  | zero => rw [contact];exact a.trial ((flag a.room.1 y).trans g)
  | succ k ih =>
    have y_pos : 0<y := by
      have h : y≠0 := by rintro rfl;exact zero_good g.bad
      omega
    have q := transfer a y_pos g.1
    have h := ih (divide q a.room.1) g.2
    have l := later (restart m y) (y/13) k
    have u := a.roomFor a.bound
    have v := q.roomFor q.bound
    have r : lastX m y+13=restart m y := rfl
    rw [contact]
    rw [←run_add,←run_add] at h
    rw [show tickAt p s (contact (restart m y) (y/13) k)=
        gap p s (m+y)+(gap p (finish p (m+y)) (lastX m y)+
          tickAt p (finish p (lastX m y)) (contact (restart m y) (y/13) k)) by
      unfold tickAt gap finish visit at *;omega]
    exact h

theorem causal (p : Nat) {y k : Nat} (g : FirstHot y k) :
    HotTrial (run ((code p plan).row (Growth.input p y)) (visit p (contact 2 y k))) := by
  have f := late_trial (start p y) g
  rw [tickAt,←run_add,Nat.add_sub_of_le (by unfold visit meet;omega)] at f
  rw [encoded _ _ _ _ (planned p y)]
  exact f

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division
