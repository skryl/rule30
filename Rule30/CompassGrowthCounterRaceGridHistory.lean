import Rule30.CompassGrowthCounterRaceGridFields

/-!
The mechanical reader starts once. Every checkpoint below
is on that one uninterrupted path. The absolute tick is used
only in statements about the path.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
open Stop (detector)
open Rebound (digit)

def seenAt (b : Board) (x t : Nat) := watch (mark .enter (east x)) b.initial t

structure Seen (b : Board) (x y t : Nat) (c : State) (j : Int) : Prop where
  source : ∃k,iterateSource single (root x y) k=c
  station : seenAt b x t=mark c.pc j
  current : At c j (b.atTick t)
  prior : ∀u<t,¬detector.fires (b.atTick u)

variable {b : Board} {x y n i j t k : Nat} {c c' : State} {p p' : Int}

private theorem last_step (c : State) (k : Nat) :
    iterateSource single c (k+1)=single (iterateSource single c k) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih (single c)

theorem Seen.step (v : Seen b x y t c p) (l : c.pc≠.stop) (e : single c=c')
    (g : Follows c.pc p (b.atTick t) c'.pc p' k) :
    Seen b x y (t+k) c' p' := by
  obtain ⟨u,q,a,h,s⟩ := v.current.advance (fun w => l ((live _).mp w))
  rw [e] at a h
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨m,d⟩ := v.source
    exact ⟨m+1,by rw [last_step,d,e]⟩
  · rw [seenAt,plus,←seenAt,v.station]
    exact g.actual.1
  · obtain ⟨d,r,f⟩ := a
    obtain ⟨w,o,z⟩ := g
    rw [r] at o
    cases o
    rw [Board.later,←f,z] at h
    exact h
  obtain ⟨d,r,_⟩ := a
  obtain ⟨w,o,_⟩ := g
  rw [r] at o
  cases o
  intro m z
  by_cases i : m<t
  · exact v.prior m i
  have y := s (m-t) (by omega)
  rwa [Board.later,Nat.add_sub_of_le (by omega)] at y

theorem Seen.gap (v : Seen b x y t c p) (g : Follows c.pc p (b.atTick t) c'.pc p' k)
    {u : Nat} (a : 0<u) (h : u<k) : (seenAt b x (t+u)).wait.val≠0 := by
  rw [seenAt,plus,←seenAt,v.station]
  exact g.actual.2 _ a h

theorem Fit.opened (a : Fit b n i j x y) : Seen b x y 0 (root x y) (east x) := by
  refine ⟨⟨0,rfl⟩,rfl,?_,fun u h => by omega⟩
  have g := At.enter a.start
  rwa [a.date] at g

structure Pass (b : Board) (x y u m k : Nat) : Prop where
  ready : Ready b u m k
  started : Seen b x y (check b u m 1) (debit u m 1) (spot u 1)

theorem Fit.first (a : Fit b n i j x y) : Pass b x y x y (count i j+1) := by
  refine ⟨a.start,?_⟩
  have g := enterY a.start.room
  rw [a.date] at g
  rw [checkFirst,a.date]
  exact a.opened.step (fun h => by cases h) (Grid.first x a.positive) g

theorem passOf {m : Nat} (a : Ready b 0 m k)
    (v : Seen b x y (b.date 0 m+25) (beginY m) 0) : Pass b x y 0 m k := by
  refine ⟨a,?_⟩
  rw [checkFirst,show b.date 0 m+293=b.date 0 m+25+268 by omega]
  exact v.step (fun h => by cases h) (openY a.room.active) (startY a.room)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
