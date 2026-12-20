import Rule30.LampStopOctaveRankRouted

/-!
The first write makes a physical difference to the second, and the
second to the routed result. This file characterizes the exact inputs
where each individual intervention changes a later bit.
-/
namespace Rule30.LampStop.Octave.Rank.Routed
open Half (clock)
open Half.Band (Idle)
open HiddenTile (Strip tick)
open HiddenTile.Relay (put)
open HiddenTile.Cascade (change edit)
open TrackSpool.Quotient.Delay
open TrackSpool.Quotient.Delay.Pace
open Ruler (frame)
set_option maxHeartbeats 2000000

def flip (x : Row) (i : Int) := put x i (!(x i))
def flipped (z i : Nat) := change z i (!(z.testBit i))

def Effects (x : Row) (a b c d v : Bool) :=
  frame (flip x (-19)) 1 (-21)=((d ^^ (a || b || c)) ^^ !(a || (b && c))) ∧
  frame (flip x (-19)) 5 (-29)=(result a b c d v ^^ !(a || b || c)) ∧
  frame (flip (frame x 1) (-21)) 4 (-29)=(result a b c d v ^^ (!b && !c && (!a || d))) ∧
  frame (flip x (-29)) 5 (-29)=(!result a b c d v)

private theorem table (a b c d v e : Bool) :
    let z := word a b c d v e
    (tick (flipped z 10)).testBit 8=((d ^^ (e || b || c)) ^^ !(e || (b && c))) ∧
    (Select.advance (flipped z 10) 5).testBit 0=(result e b c d v ^^ !(e || b || c)) ∧
    (Select.advance (flipped (tick z) 8) 4).testBit 0=
      (result e b c d v ^^ (!b && !c && (!e || d))) ∧
    (Select.advance (flipped z 0) 5).testBit 0=(!result e b c d v) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases v <;> cases e <;> decide +kernel

variable {x : Row} {a b c d v e : Bool} {m : Nat}

private theorem one {n w : Nat} (h : Strip x (-29) n w) (i : Nat) (l : i<n) :
    Strip (flip x (-29+↑i)) (-29) n (flipped w i) := by
  rw [flip,h i l]
  exact edit h i _

theorem route (q : Strip x (-29) 18 (word a b c d v e)) :
    Effects x e b c d v := by
  have i := one q 10 (by decide)
  have j := one (Select.steps q 1) 8 (by decide)
  have l := one q 0 (by decide)
  obtain ⟨s,t,u,w⟩ := table a b c d v e
  exact ⟨(Select.steps i 1 8 (by decide)).trans s,(Select.steps i 5 0 (by decide)).trans t,
    (Select.steps j 4 0 (by decide)).trans u,(Select.steps l 5 0 (by decide)).trans w⟩

theorem causal (z : Strip x (-29) 29 plate)
    (h : Idle clock x 0 (146+68*m))
    (r : Strip (frame x (146+68*m)) 0 (Charge.room a) (Charge.word a))
    (p : m%1024=index b c d v%1024) :
    let y := frame x (146+68*m)
    Effects (frame y 19) a b c d v ∧ ∀f,Effects (frame (put y 8 f) 19) f b c d v := by
  have q := gate z h r p
  have f := route (pulse q a)
  rw [Rank.ordinary (Next.first (seat z) h r (clocked p))] at f
  exact ⟨f,fun i => route (pulse q i)⟩

end Rule30.LampStop.Octave.Rank.Routed
