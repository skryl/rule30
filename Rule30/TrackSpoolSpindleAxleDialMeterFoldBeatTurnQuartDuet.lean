import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartRegister

/-!
The alternating program continues directly into four more
independently writable sites. Its generated Boolean carry
will select the sign of another arithmetic operation.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet
set_option maxHeartbeats 1500000
set_option maxRecDepth 6600

structure Box where
  late : Bool
  dir : Bool
  value : Fin 4
  west : Fin 16
deriving Repr, DecidableEq

def Box.lo (x : Box) := x.value.val.testBit 0
def Box.hi (x : Box) := x.value.val.testBit 1
def Box.reg (x : Box) : Reg := ⟨if x.late then 10 else 5,x.lo,x.dir,x.hi⟩
def Box.seed (x : Box) := Plan.Packed.join 1 4 x.west.val x.reg.seed
def Box.lane (x : Box) :=
  128*x.late.toNat+64*x.dir.toNat+16*x.value.val+x.west.val

def perm := 0xfecdba8910235467dcef89ba4576102332014576fecd98abba89dcef0132675454760123ab89efcd76452310fecdab98cdfeab981023675467450123cdefab8976451023dcefba8923107645cdef89ab98bafedc230154767654012398abfecd89abfedc76540123efcd98ba5467320154673201ab98cdfe89bacdfe01235476
def Box.next (x : Box) : Box :=
  ⟨!x.late,x.dir ^^ (x.late && x.lo),
    if x.late then x.value else ⟨(x.value.val+if x.dir then 1 else 3)%4,by omega⟩,
    ⟨(perm >>> (4*x.lane))%16,by omega⟩⟩

theorem range (x : Box) : x.lane<256 := by
  unfold Box.lane
  cases x.late <;> cases x.dir <;> simp <;> omega

theorem aligns (x : Box) : phase x.reg.script=54 ∧ x.next.reg=x.reg.next := by
  rcases x with ⟨p,d,v,w⟩
  revert p d v w
  decide +kernel

def wide (t : Nat) := emit256 (clock (54+t))
where
  emit256 (v : Nat) :=
    (if v.testBit 0 then Plan.Packed.ones 256 else 0) |||
    ((if v.testBit 1 then Plan.Packed.ones 256 else 0) <<< 256)
def go (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => Plan.Packed.update 256 (Plan.Packed.join 256 55 (go x t) (wide t))
def sample (x : Nat) (k : Nat) := go x k &&& Plan.Packed.ones (256*55)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet
