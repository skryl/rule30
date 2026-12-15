import Rule30.CompassGrowthCounterRaceImpulseAlarm

/-!
The grid reader retains its positions relative to a fixed
dock. Its initial eastward sweep spends an extra 286 ticks
per unit. Upon the first zero the time shift becomes fixed.
The row itself remains in the laboratory coordinates.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
open Grid (Board Room spot)
open Stop (detector)

def panel (o : Int) (z : Row) : Row := fun j => z (o+j)
def Layout.delay (l : Layout) := 286*l.y
def Layout.read (l : Layout) (t : Nat) := panel l.dock (l.row t)
def Layout.fast (l : Layout) (t : Nat) := l.delay+t
def slow (i : Nat) := 572*i+7
def extra (f : Bool) := if f then 286 else 0
def test (l : Layout) (b : Board) (m i : Nat) (f : Bool) :=
  if f then slow i else l.fast (Grid.check b 0 m i)

structure Plan (l : Layout) (b : Board) : Prop extends Valid l where
  joined : 2*l.x+l.y=b.u
  clear : l.fast b.alarm+14≤l.close
  same : b.u≤b.h ↔ l.length≤l.timer

structure Visit (l : Layout) (b : Board) (x m k : Nat) (f : Bool) : Prop where
  plan : Plan l b
  ready : Grid.Ready b x m k
  pace : if f then x=l.x ∧ m=l.y else x=0 ∧ l.day≤l.fast (b.date 0 m)

variable {l : Layout} {b : Board} {x m i k t : Nat} {f : Bool}

theorem Plan.last (p : Plan l b) :
    l.alarm=l.fast b.alarm+1716*(l.pad-l.x) := by
  have g := p.divisible
  have h := p.inside
  have u := p.joined
  unfold Layout.alarm Layout.length Rebound.limit Layout.fast Layout.delay Board.alarm
  omega

theorem Plan.before (p : Plan l b) (h : t≤b.alarm) : l.fast t≤l.alarm := by
  rw [p.last]
  unfold Layout.fast
  omega

theorem Plan.back (p : Plan l b) :
    l.day≤l.fast (b.date 0 (Grid.quote l.x l.y)) := by
  have u := p.joined
  have h := p.positive
  unfold Layout.day Layout.fast Layout.delay Grid.quote Board.date
  omega

theorem Visit.order (a : Visit l b x m k f) : x=l.x ∧ m=l.y ∨
    x=0 ∧ l.day≤l.fast (b.date 0 m) := by
  have g := a.pace
  split at g
  · exact .inl g
  exact .inr g

theorem Visit.clock (a : Visit l b x m k f) :
    test l b m m f=l.fast (Grid.check b x m m) := by
  have q := a.pace
  have h := a.plan.joined
  unfold test
  split
  · split at q <;> try contradiction
    unfold Layout.fast Layout.delay slow Grid.check Board.date Rebound.scan
    omega
  split at q <;> try contradiction
  rw [q.1]

theorem Visit.next (a : Visit l b x m (k+1) f) :
    Visit l b 0 (Grid.quote x m) k false := by
  have h := a.ready
  obtain ⟨g,u,t⟩ : Grid.Turn b x m k := by cases h with | pass r p w => exact ⟨r,p,w⟩
  refine ⟨a.plan,t,?_⟩
  simp only [Bool.false_eq_true,if_false,true_and]
  rcases a.order with ⟨e,d⟩|⟨e,d⟩
  · rw [e,d];exact a.plan.back
  subst x
  unfold Grid.quote Layout.fast Board.date at *
  omega

theorem stepTest (l : Layout) (b : Board) (m i : Nat) (f : Bool) :
    test l b m (i+1) f=test l b m i f+(286+extra f) := by
  cases f
  · simp [test,extra,Layout.fast,Grid.checkNext,Nat.add_assoc]
  simp [test,slow,extra];omega

theorem Visit.eastBound (a : Visit l b x m k f) (h : i≤m) :
    test l b m i f+17≤l.alarm := by
  have g := a.plan.before (a.ready.room.eastBound (Nat.le_refl _))
  have r := a.clock
  cases f <;> simp only [test,Layout.fast,Grid.check,Rebound.scan,slow,
    Bool.false_eq_true,if_false,if_true] at * <;> omega

theorem Visit.startBound (a : Visit l b x m k f) :
    l.fast (b.date x m+25)+268≤l.alarm := by
  have u := a.plan.before (a.ready.room.eastBound (i:=1) a.ready.room.active)
  unfold Layout.fast Grid.check Rebound.scan at u
  unfold Layout.fast
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
