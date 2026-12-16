import Rule30.PentaTollEyeLatchWord

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false

/-- Each numeral is a packed horizontal slice of the cone. -/
structure Record where
  start : Nat
  launch : Nat
  panel : Nat
  pick : Nat
  half : Nat
  leave : Nat
  edge : Nat
  gate : Nat
  finish : Nat
  changed : Nat
  other : Nat
  edit : Nat

structure Runs (w : Record) : Prop where
  launch : Across w.start 10205 257746 w.launch
  panel : Across w.launch 58901 139944 w.panel
  pick : Across w.panel 87 139770 w.pick
  half : Across w.pick 344 139082 w.half
  leave : Across w.half 10205 118672 w.leave
  edge : Across w.leave 58901 870 w.edge
  gate : Across w.edge 87 696 w.gate
  finish : Across w.gate 344 8 w.finish
  changed : Across w.edit 344 139082 w.changed
  other : Across w.changed 69537 8 w.other
  edit : w.edit=(w.pick ^^^ (1 <<< 70101))


/-- At tick t the surviving cone starts at t−139074. -/
def Slice (x : Row) (t a : Nat) :=
  Packet.Has (run x t) (↑t-139074) (8+2*(139074-t)) a

def Region (x : Row) (z : Nat) := Packet.Has x (-139074) 278156 z

variable {w : Record} {x : Row} {a d t u n : Nat}
theorem seed (h : Region x a) : Slice x 0 a := h

theorem advance (p : Slice x t a) (b : Across a u n d)
    (k : 8+2*(139074-t)=n+2*u) (e : n=8+2*(139074-(t+u))) :
    Slice x (t+u) d := by
  unfold Slice at *
  rw [k] at p
  rw [run_add,show ↑(t+u:Nat)-139074=(↑t: Int)-139074+↑u by omega,←e]
  exact b p

theorem altered (s : Slice x 69193 a) :
    Packet.Has (flip (run x 69193) 220) (-69881) 139770 (a ^^^ (1 <<< 70101)) := by
  intro i l
  have b : a.testBit i=run x 69193 (-69881+↑i) := s i l
  rw [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,b,flip]
  split
  · next h => simp [show i=70101 by omega,h]
  · next h => simp [show i≠70101 by omega,show 70101≠i by omega]

end Rule30.Penta.Toll.EyeLatch
