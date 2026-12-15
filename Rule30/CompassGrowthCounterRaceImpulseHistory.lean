import Rule30.CompassGrowthCounterRaceImpulseDistinct

/-!
An uninterrupted path from the original input. At every
instruction the ordinary source, the local observer and the
Rule 30 row are related, and no earlier detector tick fired.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
open Stop (detector)
open Grid (Board spot reach)

def Layout.boot (l : Layout) := mark true .enter (Grid.east l.x)
def Layout.seen (l : Layout) := watch l.dock l.boot l.initial

structure Seen (l : Layout) (t : Nat) (c : Grid.State) (f : Bool) (j : Int) : Prop where
  source : ∃k,iterateSource Grid.single (Grid.root l.x l.y) k=c
  station : l.seen t=mark f c.pc j
  current : At c l.dock f j (l.row t)
  prior : ∀u<t,¬detector.fires (l.row u)

variable {l : Layout} {b : Board} {t x y m i k : Nat} {c c' : Grid.State}
variable {f g : Bool} {j j' : Int}

theorem Layout.continue (l : Layout) (t n : Nat) :
    l.seen (t+n)=watch l.dock (l.seen t) (l.row t) n :=
  plus ..

private theorem last_step (c : Grid.State) (k : Nat) :
    iterateSource Grid.single c (k+1)=Grid.single (iterateSource Grid.single c k) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih (Grid.single c)

theorem Seen.step (v : Seen l t c f j) (h : c.pc≠.stop) (e : Grid.single c=c')
    (p : Follows l.dock f c.pc j (l.row t) g c'.pc j' k) :
    Seen l (t+k) c' g j' := by
  obtain ⟨u,y,q,a,r,s⟩ := v.current.advance (fun w => h ((Grid.live _).mp w))
  rw [e] at a r
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨m,d⟩ := v.source
    exact ⟨m+1,by rw [last_step,d,e]⟩
  · rw [Layout.continue,v.station]
    exact p.actual.1
  · obtain ⟨rfl,d,a,z⟩ := a
    obtain ⟨rfl,w,p,v⟩ := p
    rw [a] at p
    cases p
    rw [Layout.later,←z,v] at r
    exact r
  obtain ⟨_,d,a,_⟩ := a
  obtain ⟨_,w,p,_⟩ := p
  rw [a] at p
  cases p
  intro n z
  by_cases i : n<t
  · exact v.prior _ i
  have q := s (n-t) (by omega)
  rwa [Layout.later,Nat.add_sub_of_le (by omega)] at q

theorem Seen.gap (v : Seen l t c f j) (p : Follows l.dock f c.pc j (l.row t) g c'.pc j' k)
    {n : Nat} (a : 0<n) (h : n<k) : (l.seen (t+n)).core.wait.val≠0 := by
  rw [Layout.continue,v.station];exact p.actual.2 _ a h

structure Pass (l : Layout) (b : Board) (x m k : Nat) (f : Bool) : Prop where
  visit : Visit l b x m k f
  first : Seen l (test l b m 1 f) (Grid.debit x m 1) f (spot x 1)

theorem Visit.open (a : Visit l b l.x l.y k true) :
    Seen l 0 (Grid.root l.x l.y) true (Grid.east l.x) :=
  ⟨⟨0,rfl⟩,rfl,.enter a,fun _ h => by omega⟩

theorem Visit.launch (a : Visit l b l.x l.y k true) : Pass l b l.x l.y k true :=
  ⟨a,a.open.step (fun u => by cases u) (Grid.first _ a.plan.positive) a.plan.enter⟩

theorem beginPass (a : Visit l b 0 m k false)
    (v : Seen l (l.fast (b.date 0 m+25)) (Grid.beginY m) false 0) :
    Pass l b 0 m k false := by
  refine ⟨a,?_⟩
  rw [show test l b m 1 false=l.fast (b.date 0 m+25)+268 by
    simp [test,Layout.fast,Grid.checkFirst];omega]
  exact v.step (fun u => by cases u) (Grid.openY a.ready.room.active) a.enter

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
