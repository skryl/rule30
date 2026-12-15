import Rule30.DoubleTapeProbeBeamLocal

/-! Streaming observer. Its retained data are a label, the field
widths, the current depth, and four bits of clock phase. The
response sees only the instruction and one incoming bit per
physical tick. The whole measurement fits before it returns. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
open Sweep
set_option Elab.async false

structure Sensor (Q : Type) where
  state : Sweep.Watch Q
  west : Nat
  residue : Fin 16

variable {Q : Type} {s : Sensor Q} {t h : Nat}

def scale (s : Sensor Q) := s.state.k+s.state.l
def baseRow (s : Sensor Q) (t : Nat) := Store.mk (start t) s.state.k s.state.l
def full (s : Sensor Q) (t : Nat) : Control Q := ⟨s.state.pc,baseRow s t⟩
def lead (s : Sensor Q) (i : Two.Instr Q) := Sweep.pause s.state i
def pad (k h : Nat) := radix (k+1)*(h+2)

def close (s : Sensor Q) (h : Nat) (q : Sweep.Plan Q) : Sensor Q × Nat :=
  let cost := q.delay+pad (scale s) h
  (⟨⟨q.pc,q.k,q.l⟩,s.west+h,⟨(s.residue.val+cost)%16,by omega⟩⟩,cost)

def response (s : Sensor Q) (i : Two.Instr Q) (f : Nat → Bool) : Sensor Q × Nat :=
  let u := scan (scale s) (s.residue.val+lead s i) s.west f
  close s u.1 (route s.state.pc (gauge s.state) u.2 i)

def incoming (s : Sensor Q) (t : Nat) (i : Two.Instr Q) (h : Nat) :=
  bitAt (t+lead s i) (scale s) s.west h

def distance (s : Sensor Q) (t : Nat) (i : Two.Instr Q) :=
  seek (scale s) (incoming s t i (ticks (scale s)))

def dispatch (s : Sensor Q) (t : Nat) (i : Two.Instr Q) :=
  response s i (incoming s t i (distance s t i))

theorem distance.correct (l : s.west≤address (scale s)) (t : Nat) (i : Two.Instr Q) :
    s.west+distance s t i=address (scale s) := by
  have a : address (scale s)<ticks (scale s) := address.less _
  have b : s.west+(address (scale s)-s.west)=address (scale s) := by omega
  rw [distance,incoming,seek.future b (by omega),b]

theorem response.local {f : Nat → Bool} {i : Two.Instr Q}
    (a : s.residue.val=t%16) (b : s.west+h=address (scale s))
    (m : ∀ u<contact (scale s) h, f u=incoming s t i h u) :
    response s i f=close s h (issue s.state.pc (baseRow s t) i) := by
  have p : (s.residue.val+lead s i)%16=(t+lead s i)%16 := by omega
  have e : Origin (baseRow s t).mem := ⟨_,rfl⟩
  rw [response,scan.local p b m,Sweep.issue,Sweep.measure,Sweep.listen.correct (e.after _)]
  have v : advance (baseRow s t).mem (Sweep.lead (baseRow s t) i)=
      start (t+lead s i) := (advance.add ..).symm
  rw [v]
  rfl

theorem dispatch.ready (a : s.residue.val=t%16) (l : s.west≤address (scale s))
    (i : Two.Instr Q) :
    dispatch s t i=close s (distance s t i) (issue s.state.pc (baseRow s t) i) :=
  response.local a (distance.correct l t i) (fun _ _ => rfl)

theorem response.room (s : Sensor Q) (i : Two.Instr Q) (f : Nat → Bool) :
    256*lead s i+contact (scale s) (seek (scale s) f)≤256*(response s i f).2 := by
  let u := scan (scale s) (s.residue.val+lead s i) s.west f
  let q := route s.state.pc (gauge s.state) u.2 i
  have b : lead s i+2*radix (scale s)≤q.delay :=
    (route.lower s.state.pc (gauge s.state) u.2 i).1
  change 256*lead s i+contact (scale s) u.1≤256*(q.delay+pad (scale s) u.1)
  rw [contact,pad,Nat.mul_succ (ticks _),Nat.mul_succ (radix _),Nat.mul_succ (radix _),
    ticks,Nat.mul_assoc 256 (radix _) _,radix.double]
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
