import Rule30.MovingReelGaugeEdit

/-!
The active-low test can occur anywhere inside a stream. With a marker
present it restores the marker and the complete lower continuation.
-/
namespace Rule30.MovingReel.Ballot
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Queue.Flare (bit lit first)
open Cancel.Feedback.Cascade (Low Stamp Mount load pull)
open Gauge (base check pulse window Shield Clear)

def arm (z : Row) : Row := fun j => if j<6 then check j else z j
def locked := arm (Cancel.Feedback.target false)

variable {x y z : Row} {k : Nat}

theorem low (z : Row) : Low (arm z) check :=
  fun _ l=>by rw [arm,if_pos l]

theorem high (a : Shield z) : Shield (arm z) := by
  rw [Shield,Stamp,Center.words_equal (y:=z) (b:=6)
    (fun i _=>by rw [arm,if_neg (by omega)])]
  exact a

theorem legal : Shield (Cancel.Feedback.target false) := by unfold Shield Stamp;decide +kernel

theorem approach (h : Low z check) (a : Shield z) :
    Low (run z 132) pulse ∧ Gauge.allowed (run z 132) 0 := by
  have p := Gauge.below h a (Nat.le_refl 132)
  rw [Gauge.deliver] at p
  refine ⟨p,?_⟩
  rw [Gauge.allowed,Center.words_equal (y:=run (Cancel.Feedback.Cascade.mask 314 z) 132) (b:=6)
    (fun i _=>Gauge.shielded h (by omega))]
  exact Cancel.Feedback.andRight (s:=Cancel.limit 6) (by decide +kernel) (Stamp.after a 132).2

theorem after (h : Low z check) (a : Shield z) (l : 140≤k) :
    Cancel.Held (run z k) ((3+(k-140))%11) := by
  have p := approach h a
  rw [show k=132+(8+(k-140)) by omega,run_add,run_add]
  simpa only [show 132+(8+(k-140))=k by omega] using
    Cancel.Feedback.heldAfter (Gauge.renew p.1 p.2) (by decide) (k-140)

theorem aligned (h : Low z check) (a : Shield z) (g : Low x check) (b : Shield x) (k : Nat) :
    Low (run z k) (run x k) := by
  intro j l
  by_cases m : k≤132
  · rw [Gauge.below h a m _ l,Gauge.below g b m _ l]
  by_cases n : 140≤k
  · rw [(after h a n).1 _ l,(after g b n).1 _ l]
  have p := approach h a
  have q := approach g b
  rw [show k=132+(k-132) by omega,run_add,run_add,
    (Gauge.track p.1 p.2 (by omega)).west _ l,(Gauge.track q.1 q.2 (by omega)).west _ l]

theorem mounted (a : Shield z) (l : Low z (load locked 143 y)) :
    Mount locked y (arm z) z 143 := by
  refine ⟨l,fun _ t=>by rw [arm,if_neg (by omega)],fun k _=>?_⟩
  exact aligned (low _) (high a) (low _) (high legal) k

theorem returns : Low (run locked 143) base := by
  intro j l
  rw [locked,(after (low _) (high legal) (show 140≤143 by decide)).1 _ l,Gauge.base,periodic]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by unfold Cancel.color;omega)

theorem rejected (a : Shield z) (l : Low z (load locked 143 y)) (c : Clear y) :
    Low (run z 143) y ∧ Shield (run z 143) ∧ ∀k≤143,¬lit (run z k) := by
  have m := mounted a l
  refine ⟨m.endLow (fun _ h t=>(c _ h).trans (returns _ t).symm),?_,?_⟩
  · rw [Shield,m.sameStamp (Nat.le_refl 143) _]
    exact (after (low _) (high a) (show 140≤143 by decide)).2
  intro k n
  rw [m.dark (by omega)]
  exact Gauge.quiet (low _) (high a) k

end Rule30.MovingReel.Ballot
