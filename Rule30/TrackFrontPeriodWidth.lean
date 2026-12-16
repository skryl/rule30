import Rule30.TrackFrontPeriodBack

namespace Rule30.TrackFront.Period
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot)
open Coupler.Wicket.Compact (Loop)
set_option maxRecDepth 4096
set_option Elab.async false
set_option maxHeartbeats 450000

variable {r : Nat → Row} {q a b i j : Int} {p : Nat}

theorem distinct (h : Cycle r b p) (g : Spot (r 0) q a)
    (l : a-143≤i) (u : i<j) (d : j+1<b) :
    serial p (trace r i)≠serial p (trace r j) := by
  intro e
  have f := equal h (by omega) d e
  have w : Base (r 0) (min j a + 1) (q+(i-j)+(min j a+1)) := by
    intro k v
    rw [←f k (by omega),g.1 _ (by omega)]
    congr 1;omega
  have t := QueueVeto.FuseTrack.Phase.agree g.1 w
  by_cases v : a≤j
  · apply g.2
    rw [w _ (by omega)]
    exact same (by omega)
  omega

theorem cap (h : Cycle r b p) (g : Spot (r 0) q a) :
    b-a+142≤↑(room p).1 := by
  let s (n : Nat) := a-143+↑n
  let M := (room p).1
  apply Int.le_of_not_gt
  intro l
  let f (n : Nat) := serial p (trace r (s (min n M)))
  have t (n : Nat) : f n<M :=
    (size (legal h (i:=s (min n M)) (by unfold s M;omega))).1
  obtain ⟨x,y,d,e,v⟩ := Cascade.duplicate M f t
  exact distinct h g (i:=s (min x M)) (j:=s (min y M))
    (by unfold s;omega) (by unfold s;omega) (by unfold s M at *;omega) v

theorem width {m n : Nat} (h : Loop r a n m) :
    n+142≤(room (11*m)).1 := by
  have r₁ : Cycle r (a+↑n) (11*m) := ⟨by have := h.positive;omega,h.rule,h.closes⟩
  have e := cap r₁ (Coupler.Wicket.spot h.start.1)
  omega

end Rule30.TrackFront.Period
