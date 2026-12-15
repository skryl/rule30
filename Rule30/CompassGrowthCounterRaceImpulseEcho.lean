import Rule30.CompassGrowthCounterRaceImpulsePass

/-!
Deleting the first slow test cancels every subsequent
quotient endpoint at its original time and position. The
actual observer changes course immediately. The later
comparisons use fixed laboratory events in both orbits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
open Grid (Board spot)
open Rebound (digit pin scan)
open Stop (detector)

variable {l : Layout} {b : Board} {m k t : Nat}

theorem Plan.erased (p : Plan l b) (u : l.day≤l.fast t) (h : t≤b.alarm)
    (j : Int) (r : 0≤j) :
    run l.erased (l.fast t-l.day) (l.dock+j)=run ether (l.fast t) (l.dock+j) := by
  have v := p.clear
  have e := p.inside
  unfold Layout.close Layout.fast at v
  rw [p.cancel.2.1,←run_add,Nat.add_sub_of_le u,Layout.west,
    (under _).2 _ (by unfold Layout.fast;omega) _
      (by unfold Layout.dock Layout.base Grid.east right Layout.fast;omega)]

def endTime (l : Layout) (b : Board) (m : Nat) := l.fast (Grid.check b 0 m m)
def endSite (l : Layout) (m : Nat) := l.dock+pin m

theorem Visit.echo (a : Visit l b 0 m k false) :
    l.day<endTime l b m ∧
    l.row (endTime l b m) (endSite l m)=true ∧
    run l.erased (endTime l b m-l.day) (endSite l m)=false := by
  have u : l.day≤l.fast (b.date 0 m) := (show 0=0 ∧ _ from a.pace).2
  have e : l.day<endTime l b m := by
    unfold endTime Grid.check Layout.fast scan
    unfold Layout.fast at u
    omega
  refine ⟨e,?_,?_⟩
  · have g := a.raw (Nat.le_refl _)
    rw [Layout.read,panel,Gate.spotPin,decide_eq_true rfl] at g
    exact g
  have h := a.ready.room.eastBound (Nat.le_refl _)
  unfold endTime endSite at *
  rw [a.plan.erased (Nat.le_of_lt e) (by omega) _ (by unfold pin;omega),periodic,
    Queue.Flare.same (j:=10) (by
      unfold Layout.fast Layout.delay Layout.dock Layout.base Grid.east Grid.check Board.date pin scan
      omega)]
  decide

theorem Visit.changed (a : Visit l b l.x l.y (k+1) true) :
    Follows l.dock true (.debit 0) (spot l.x l.y) (l.row l.day)
      false .back (Grid.reach l.x l.y 0) 17 ∧
    Follows l.dock true (.debit 0) (spot l.x l.y) l.erased
      true (.debit 1) (spot l.x (l.y+1)) 572 := by
  constructor
  · have g := a.returning a.turn.zero
    rw [a.turn.zero] at g
    exact g
  refine ⟨rfl,286,?_,Grid.updated ..⟩
  have e : l.erased l.pin=false := by rw [a.plan.cancel.2.1,a.plan.zero]
  rw [issue,Grid.issue,panel,validPin,show l.base+pin l.y=l.pin by rfl,e];rfl

structure Catch (l : Layout) : Prop where
  station : l.seen l.day=mark true (.debit 0) (spot l.x l.y)
  quiet : ∀t<l.day,¬detector.fires (l.row t)
  one : l.row l.day l.pin=true
  zero : l.erased l.pin=false
  only : ∀i,i≠l.pin → l.erased i=l.row l.day i
  exact : l.erased=run l.west l.day
  original : step (l.row l.day) (l.pin+1)=false
  changed : step l.erased (l.pin+1)=true
  reverse : l.seen (l.day+17)=mark false .back (Grid.reach l.x l.y 0)
  advance : watch l.dock (l.seen l.day) l.erased 572=mark true (.debit 1) (spot l.x (l.y+1))
  silent : ¬detector.eventually l.erased

theorem Visit.caught (a : Visit l b l.x l.y (k+1) true) : Catch l := by
  have g := a.launch.last
  have s := g.station
  simp only [Grid.debit,a.turn.zero] at s
  have e : l.seen l.day=mark true (.debit 0) (spot l.x l.y) := s
  obtain ⟨q,h,u⟩ := a.plan.cancel
  exact ⟨e,g.prior,q,by rw [h,a.plan.zero],u,h,a.plan.write.1,a.plan.write.2,
    by rw [Layout.continue,e];exact a.changed.1.actual.1,
    by rw [e];exact a.changed.2.actual.1,a.plan.veto⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
