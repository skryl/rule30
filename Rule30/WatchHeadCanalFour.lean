import Rule30.WatchHeadCanalFourClock

/-! Period-four obstruction. The two sites just above the shared
header origin cannot both vary. In particular, a single program
switch above the origin is invisible to every western detector when
the first data tap stays fixed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Four
open Fast (Clock)
open Ruler (frame)

structure Paired (x y : Clock) : Prop where
  first : x.P=4
  second : y.P=4
  origin : x.d=y.d
  pin : x.tap 1=y.tap 1
  shared : x.x (x.d+1)=y.x (y.d+1) ∨ x.x (x.d+2)=y.x (y.d+2)
  low : ∀ i≤x.d, x.x i=y.x i

variable {x y : Clock} (p : Paired x y)

include p

theorem Paired.boundary (t : Nat) :
    frame x.x t (x.d-2)=frame y.x t (x.d-2) ∧
    (frame x.x t (x.d-2) || frame x.x t (x.d-1))=
      (frame y.x t (x.d-2) || frame y.x t (x.d-1)) := by
  have q : (scene x.x x.d 0).score=(scene y.x y.d 0).score := by
    rw [score x p.first,score y p.second,p.origin,p.pin]
  have h (i : Int) (l : i≤0) : x.x (x.d+i)=y.x (y.d+i) := by
    rw [←p.origin];exact p.low _ (by omega)
  have same (u : deep x.x x.d 0=true) (v : deep y.x y.d 0=true) :
      frame x.x 0 (x.d+1)=frame y.x 0 (y.d+1) := by
    rcases p.shared with e|e
    · rwa [Ruler.origin,Ruler.origin]
    rw [((adjacent x.x x.d 0 (shifted x p.first _ _ (by omega))).2 u).2,((adjacent y.x y.d 0 (shifted y p.second _ _ (by omega))).2 v).2,
      Ruler.origin,Ruler.origin,e]
  have r := linked (s:=scene x.x x.d 0) (q:=scene y.x y.d 0)
    (by simpa [scene,Ruler.origin] using h (-6) (by decide))
    (by simpa [scene,Ruler.origin] using h (-5) (by decide))
    (by simpa [scene,Ruler.origin] using h (-4) (by decide))
    (by simpa [scene,Ruler.origin] using h (-3) (by decide))
    (by simpa [scene,Ruler.origin] using h (-2) (by decide))
    (by simpa [scene,Ruler.origin] using h (-1) (by decide))
    (by simpa [scene,Ruler.origin] using h 0 (by decide))
    (fun g => ((adjacent x.x x.d 0 (shifted x p.first _ _ (by omega))).2 g).1)
    (fun g => ((adjacent y.x y.d 0 (shifted y p.second _ _ (by omega))).2 g).1) same q t
  rw [gate x p.first,gate y p.second,←p.origin] at r
  exact Prod.mk.inj r

theorem Paired.west (t : Nat) (i : Int) (l : i≤x.d-2) :
    frame x.x t i=frame y.x t i := by
  induction t generalizing i with
  | zero =>
    rw [Ruler.origin,Ruler.origin]
    exact p.low _ (by omega)
  | succ t ih =>
    by_cases a : i=x.d-2
    · rw [a];exact (p.boundary (t+1)).1
    rw [Two.rule,Two.rule,ih i l]
    by_cases b : i=x.d-3
    · rw [show i+1=x.d-2 by omega,show i+2=x.d-1 by omega,localRule,localRule,
        (p.boundary t).2]
    rw [ih _ (by omega),ih _ (by omega)]

theorem Paired.physical (t : Nat) (i : Int) (l : i≤x.d-2+↑t) :
    run x.x t i=run y.x t i := by
  have h := p.west t (i-↑t) (by omega)
  simpa [frame] using h

theorem Paired.stationary (t : Nat) (i : Int) (l : i<x.d) :
    run x.x t i=run y.x t i := by
  cases t with
  | zero => exact p.low _ (by omega)
  | succ t => exact p.physical _ _ (by omega)

theorem Paired.trace (d : Detector) (l : d.start+↑d.pattern.length≤x.d) (t : Nat) :
    d.fires (run x.x t) ↔ d.fires (run y.x t) := by
  apply forall_congr'
  intro j
  rw [p.stationary _ _ (by omega)]

theorem Paired.eventually (d : Detector) (l : d.start+↑d.pattern.length≤x.d) :
    d.eventually x.x ↔ d.eventually y.x :=
  exists_congr (p.trace d l)

theorem Paired.alarm (l : 2≤x.d) :
    Watched.alarm.eventually x.x ↔ Watched.alarm.eventually y.x :=
  p.eventually Watched.alarm l

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Four
