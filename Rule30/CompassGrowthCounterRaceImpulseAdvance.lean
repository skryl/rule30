import Rule30.CompassGrowthCounterRaceImpulseInvariant

/-!
A positive-duration simulation of the unchanged Grid table,
on the two separated fields. Between all consecutive commands
the stationary detector is dark, including the whole first
sweep before the physical launch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
open Grid (Board spot reach quote)
open Rebound (digit)
open Stop (detector)

variable {l : Layout} {b : Board} {x m i k : Nat} {f : Bool}

theorem advanceEntry (a : Visit l b l.x l.y k true) :
    Advances (Grid.root l.x l.y) l.dock true (Grid.east l.x) (l.row 0) := by
  rw [Advances,Grid.first _ a.plan.positive]
  refine ⟨579,_,_,a.plan.enter,?_,a.plan.dark ?_⟩
  · rw [Layout.later];exact .debit a (by decide) a.plan.positive
  have g := a.eastBound (i:=1) a.plan.positive
  change 579+17≤l.alarm at g;omega

theorem advanceStart (a : Visit l b 0 m k false) :
    Advances (Grid.beginY m) l.dock false 0 (l.row (l.fast (b.date 0 m+25))) := by
  rw [Advances,Grid.openY a.ready.room.active]
  refine ⟨268,_,_,a.enter,?_,a.plan.dark a.startBound⟩
  rw [Layout.later,show l.fast (b.date 0 m+25)+268=test l b m 1 false by
    simp [test,Layout.fast,Grid.checkFirst];omega]
  exact .debit a (by decide) a.ready.room.active

theorem advanceTerminal (a : Visit l b x m k f) :
    Advances (Grid.debit x m m) l.dock f (spot x m) (l.row (test l b m m f)) := by
  have p := a.eastBound (Nat.le_refl _)
  cases a.ready with
  | hot _ e h =>
    rw [Advances,Grid.yes x e]
    refine ⟨1,_,_,a.accept e,?_,a.plan.dark (by omega)⟩
    rw [Layout.later]
    exact .stop (a.plan.win h (by omega))
  | cold _ e h =>
    rw [Advances,Grid.no x e]
    refine ⟨1,_,_,a.reject e,?_,a.plan.dark (by omega)⟩
    rw [Layout.later];exact .grow (a.plan.lose h _)
  | pass _ e _ =>
    rw [Advances,Grid.turn x e]
    refine ⟨17,_,_,a.returning e,?_,a.plan.dark p⟩
    rw [Layout.later,a.atBack]
    exact .back a (Nat.zero_le _)

theorem advanceDebit (a : Visit l b x m k f) (h : i≤m) :
    Advances (Grid.debit x m i) l.dock f (spot x i) (l.row (test l b m i f)) := by
  by_cases e : i=m
  · subst i;exact advanceTerminal a
  have v : i<m := by omega
  by_cases d : digit i=2
  · rw [Advances,Grid.give x v d]
    have p := a.eastBound h
    refine ⟨1,_,_,a.grant v d,?_,a.plan.dark (by omega)⟩
    rw [Layout.later];exact .credit a v d
  rw [Advances,Grid.skip x v d]
  have u := a.eastBound (i:=i+1) v
  rw [stepTest] at u
  refine ⟨_,_,_,a.through v d,?_,a.plan.dark (by omega)⟩
  rw [Layout.later,←stepTest]
  exact .debit a (by omega) v

theorem advanceCredit (a : Visit l b x m k f) (v : i<m) (d : digit i=2) :
    Advances (Grid.credit x m i) l.dock f (spot x i+1) (l.row (test l b m i f+1)) := by
  rw [Advances,Grid.earned x m d]
  have u := a.eastBound (i:=i+1) v
  rw [stepTest] at u
  refine ⟨_,_,_,a.granted v d,?_,a.plan.dark (by omega)⟩
  rw [Layout.later,Nat.add_assoc,show 1+(285+extra f)=286+extra f by omega,←stepTest]
  exact .debit a (by omega) v

theorem advanceBack (a : Visit l b x m (k+1) f) (h : i≤quote x m) :
    Advances (Grid.back x m i) l.dock false (reach x m i)
      (l.row (l.fast (Grid.west b x m i))) := by
  have p := a.westBound h
  by_cases e : i=quote x m
  · subst i
    rw [Advances,Grid.again]
    refine ⟨1,_,_,arrive ..,?_,a.plan.dark p⟩
    rw [Layout.later,a.atNext]
    exact .beginY a.next
  have g : i<quote x m := by omega
  rw [Advances,Grid.paid g]
  refine ⟨1,_,_,toward _ _ g,?_,a.plan.dark p⟩
  rw [Layout.later];exact .refill a g

theorem advanceRefill (a : Visit l b x m (k+1) f) (h : i<quote x m) :
    Advances (Grid.refill x m i) l.dock false (reach x m i-1)
      (l.row (l.fast (Grid.west b x m i)+1)) := by
  rw [Advances,Grid.filled]
  have p := a.westBound (i:=i+1) h
  rw [Grid.westNext,Layout.fast] at p
  refine ⟨857,_,_,pay ..,?_,a.plan.dark (by unfold Layout.fast;omega)⟩
  rw [Layout.later,show l.fast (Grid.west b x m i)+1+857=l.fast (Grid.west b x m (i+1)) by
    rw [Grid.westNext];unfold Layout.fast;omega]
  exact .back a h

theorem At.advance {c : Grid.State} {z : Row} {o j : Int} (a : At c o f j z)
    (p : ¬Grid.done c) : Advances c o f j z := by
  cases a with
  | enter h => exact advanceEntry h
  | beginY h => exact advanceStart h
  | debit h _ v => exact advanceDebit h v
  | credit h v e => exact advanceCredit h v e
  | back h v => exact advanceBack h v
  | refill h v => exact advanceRefill h v
  | stop => exact False.elim (p rfl)
  | grow g =>
    exact ⟨1,f,_,⟨rfl,0,rfl,Int.add_zero _⟩,.grow (March.later g 1),fun n _ h => g ⟨n,h⟩⟩

def simulation : Two.Realizes Grid.program detector where
  Rel c z := ∃o f j,At c o f j z
  finish := by
    rintro c z ⟨_,_,_,a⟩ h
    exact a.finish h
  advance := by
    rintro c z ⟨_,_,_,a⟩ h
    obtain ⟨k,g,r,o,u,d⟩ := a.advance h
    exact ⟨k,o.bounds.1,⟨_,g,r,u⟩,d⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
