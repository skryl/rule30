import Rule30.CompassGrowthCounterRaceImpulseBits

/-!
Every tested Y zero is raw on the uninterrupted orbit. At
each successful debit the following cell becomes one. At
the terminal catch it becomes zero. Removing the catch
instead writes the one and leaves the entire timer intact.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
open Grid (Board Room spot)
open Rebound (Front pin scan)

variable {l : Layout} {b : Board} {x m i k s : Nat} {f : Bool}

theorem Visit.start (a : Visit l b 0 m k false) :
    l.read (l.fast (b.date 0 m+25)) 2=true := by
  have g : l.day≤l.fast (b.date 0 m) := (show 0=0 ∧ _ from a.pace).2
  have v := a.ready.room
  have u := v.eastBound (i:=1) v.active
  rw [Grid.checkFirst] at u
  rw [a.plan.observed _ (by omega) _ (by decide),(a.plan.follow g v _).first,
      decide_eq_true (Nat.ne_of_gt v.active)]

theorem Visit.raw (a : Visit l b x m k f) (h : i≤m) :
    l.read (test l b m i f) (spot x i+29)=decide (i=m) := by
  have g := a.pace
  unfold test
  split
  · split at g <;> try contradiction
    rw [g.1,g.2]
    exact a.plan.leading (by omega)
  split at g <;> try contradiction
  have v := a.ready.room
  rw [g.1] at v ⊢
  have u := v.eastBound h
  unfold Grid.check at *
  rw [Gate.spotPin,a.plan.observed _ (by omega) _ (by unfold pin;omega)]
  exact (a.plan.follow g.2 v _).test h

theorem Visit.adjacent (a : Visit l b x m k f) (h : i<m) :
    l.read (test l b m i f) (spot x i+29+1)=true := by
  have g := a.pace
  unfold test
  split
  · split at g <;> try contradiction
    rw [g.1]
    exact a.plan.neighbor (by omega)
  split at g <;> try contradiction
  have v := a.ready.room
  rw [g.1] at v ⊢
  have u := v.eastBound (Nat.le_of_lt h)
  unfold Grid.check at *
  rw [Gate.spotPin,a.plan.observed _ (by omega) _ (by unfold pin;omega),
      (a.plan.follow g.2 v _).prefix h _ (by decide)]
  decide

theorem readNext (l : Layout) (t : Nat) (j : Int) :
    l.read (t+1) (j+1)=localRule (l.read t j) (l.read t (j+1)) (l.read t (j+1+1)) := by
  simp only [Layout.read,panel,Layout.row,run,step,←Int.add_assoc,Int.add_sub_cancel]

theorem Visit.written (a : Visit l b x m k f) (h : i<m) :
    l.read (test l b m i f+1) (spot x i+1+29)=true := by
  rw [show spot x i+1+29=spot x i+29+1 by omega,readNext,a.raw (Nat.le_of_lt h),
    decide_eq_false (Nat.ne_of_lt h),a.adjacent h]
  rfl

theorem Valid.write (a : Valid l) :
    step (l.row l.day) (l.pin+1)=false ∧ step l.erased (l.pin+1)=true := by
  have h : l.row l.day (l.pin+1)=true := by
    have g := a.neighbor (Nat.le_refl _)
    rw [Layout.read,panel,←Int.add_assoc,validPin] at g
    exact g
  have p : l.erased l.pin=false := by rw [a.cancel.2.1,a.zero]
  rw [step,step,Int.add_sub_cancel,a.cancel.1,p,a.cancel.2.2 _ (by omega),h]
  exact ⟨rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
