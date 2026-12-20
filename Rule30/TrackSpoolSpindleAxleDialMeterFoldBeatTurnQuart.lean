import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnTempoEndless

/-!
Four cyclic instructions in one 51-ray header. The low bit of
the program is first. Each zero holds the counter and reverses
direction if odd. Each one adds or subtracts one as directed.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
open Plan.Packed (bit join update ones)
set_option maxHeartbeats 1800000

abbrev Script := Fin 16

structure Reg where
  script : Script
  lo : Bool
  dir : Bool
  hi : Bool
deriving Repr, DecidableEq

def rotate (p : Script) : Script := ⟨p.val/2+8*(p.val%2),by omega⟩
def phase (p : Script) :=
  if p.val=1 ∨ p.val=2 ∨ p.val=4 ∨ p.val=8 then 90
  else if p.val=5 ∨ p.val=10 then 54 else 6
def panel (p : Script) := (0x5b33377715260b660a7dfe88816cc14fbfd484121f9eec615405b3053eff4430a0ff1f48f178090fcf76266a44f267851e6ba05b3053eff5270487e7bb13708141fe3e91e2c44f267851e7c60243f3dd8c10f13c99e1479ae027933c28f3e242d999bbb8a920 >>> (51*p.val))%2^51
def mask (x : Nat) (l : Bool) :=
  ((x.testBit 5 ^^ x.testBit 7) && x.testBit 9) ^^ (!x.testBit 3 && x.testBit 6 && l)
def Reg.active (s : Reg) := s.script.val.testBit 0
def Reg.value (s : Reg) := s.lo.toNat+2*s.hi.toNat
def Reg.seed (s : Reg) :=
  let u := panel s.script
  u+4*s.lo.toNat+2*(s.dir ^^ mask u s.lo).toNat+s.hi.toNat
def Reg.lane (s : Reg) :=
  8*s.script.val+4*s.lo.toNat+2*s.dir.toNat+s.hi.toNat
def Reg.next (s : Reg) : Reg :=
  ⟨rotate s.script,s.lo ^^ s.active,s.dir ^^ (!s.active && s.lo),
    s.hi ^^ (s.active && (s.dir == s.lo))⟩

theorem range (s : Reg) : s.lane<128 := by
  rcases s with ⟨p,b,d,a⟩
  revert p b d a
  decide +kernel

theorem steady : ∀p : Script,phase (rotate p)=phase p := by decide +kernel

theorem arithmetic (s : Reg) :
    s.next.value=(s.value+if s.active then (if s.dir then 1 else 3) else 0)%4 ∧
    s.next.dir=(s.dir ^^ (!s.active && decide (s.value%2=1))) := by
  rcases s with ⟨p,b,d,a⟩
  revert p b d a
  decide +kernel

def emit (m w : Nat) := (if w.testBit 0 then m else 0) |||
  ((if w.testBit 1 then m else 0) <<< 128)
def wire (t : Nat) :=
  emit 0xffffffffff00ff00ffff0000ff0000ff (clock (6+t)) ||| emit 0xff00000000ff0000000000 (clock (54+t)) |||
    emit 0xff000000ff00ffff00 (clock (90+t))

def go (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => Plan.Packed.update 128 (Plan.Packed.join 128 51 (go x t) (wire t))
def sample (x : Nat) (k : Nat) := go x k &&& ones (128*51)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
