import Rule30.PentaTollEyeLatchPaths

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false

open Rule30.Two.Feedback

def word (q b : Bool) := Five.packet (address q b)
def burst (q : Bool) := Five.packet (send q)
def plateWord := 0xfd1bc9b4912b3395f6c8b8f3a3a7f19d98f14546622751e64304336f3c5756455954dff216274

/-- Positions below are packed indices in the shrinking light cone. -/
def receipt (s : Record) (q b : Bool) :=
  crop s.launch 124162 8=burst q ∧
  crop s.panel 69822 312=plateWord ∧
  s.pick.testBit 70101=b ∧
  crop s.half 69537 8=word q b ∧
  crop s.leave 54625 8=burst (q ^^ b) ∧
  crop s.edge 285 312=plateWord ∧
  s.gate.testBit 564=q ∧
  crop s.finish 0 8=word (q ^^ b) q ∧
  crop s.changed 69537 8=word q (!b) ∧
  s.other.testBit 5=(!(q ^^ b))

structure Signals (x : Row) (q b : Bool) : Prop where
  launch : Packet.Has (run x 10205) (-4707) 8 (burst q)
  face : Packet.Has (run x 69106) (-146) 312 plateWord
  pick : run x 69193 220=b
  half : Packet.Has (run x 69537) 0 8 (word q b)
  leave : Packet.Has (run x 79742) (-4707) 8 (burst (q ^^ b))
  edge : Packet.Has (run x 138643) (-146) 312 plateWord
  gate : run x 138730 220=q
  result : Packet.Has (run x 139074) 0 8 (word (q ^^ b) q)
  changed : Packet.Has (run (flip (run x 69193) 220) 344) 0 8 (word q (!b))
  other : run (flip (run x 69193) 220) 69881 5=(!(q ^^ b))

theorem inspect {s : Record} {x : Row} {q b : Bool} (h : Path x s) (r : receipt s q b) :
    Signals x q b := by
  obtain ⟨a,d,e,f,g,i,j,k,l,m⟩ := r
  exact ⟨take (k:=124162) h.launch (by decide) (by decide) a,
    take (k:=69822) h.panel (by decide) (by decide) d,
    single (k:=70101) h.pick (by decide) (by decide) e,
    take (k:=69537) h.half (by decide) (by decide) f,
    take (k:=54625) h.leave (by decide) (by decide) g,
    take (k:=285) h.edge (by decide) (by decide) i,
    single (k:=564) h.gate (by decide) (by decide) j,
    take (k:=0) h.finish (by decide) (by decide) k,
    take (k:=69537) h.changed (by decide) (by decide) l,
    single (k:=5) h.other (by decide) (by decide) m⟩

end Rule30.Penta.Toll.EyeLatch
