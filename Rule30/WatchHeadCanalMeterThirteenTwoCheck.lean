import Rule30.WatchHeadCanalMeterThirteenTwoTable

/-! Kernel checks for every allowed prefix. Neither the mark nor
the alarm is supplied to the dynamics. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Two
open Packet Plan.Packed

def stop (p : Data) := if positive p then 13 else if p.1 then 19 else 8
def frame (t : Nat) (p : Data) := cells t (index p)
def image (t z : Nat) (b : Bool) :=
  evolve (join 1 1 (clock (11+t)).toNat (join 1 19 z b.toNat)) 1 % 2^19

def wireFirst (z : Nat) (p : Data) :=
  (z &&& 0x7febf) ||| (64*(!p.1).toNat + 256*p.2.toNat)
def wireWrites (z : Nat) (p : Data) :=
  (z &&& 0x7fddf) ||| (32*p.1.toNat + 512*(!p.2).toNat)

variable (p q : Data)

set_option maxRecDepth 7000
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem startCheck :
    word p∈frame 0 p ∧ word p%32=22 ∧
      ((word p).testBit 5,(word p).testBit 9)=p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem walkCheck : ∀i : Fin (stop p),∀z∈frame i.val p,
    (clock (11+i.val)=true ∨ z.testBit 0=false) ∧
      ∀b : Bool,image i.val z b∈frame (i.val+1) p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem firstCheck : ∀z∈frame 1 p, (!z.testBit 6,z.testBit 8)=p ∧
    wireFirst z q∈frame 1 q ∧ ∀i : Fin 19, (wireFirst z q).testBit i.val=
      if i.val=8 then q.2 else if i.val=6 then !q.1 else z.testBit i.val := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem writesCheck : ∀z∈frame 2 p, (z.testBit 5,!z.testBit 9)=p ∧
    wireWrites z q∈frame 2 q ∧ ∀i : Fin 19, (wireWrites z q).testBit i.val=
      if i.val=9 then !q.2 else if i.val=5 then q.1 else z.testBit i.val := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem markCheck : ∀z∈frame 8 p, (!z.testBit 5)=positive p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem sendCheck : ∀z∈frame 13 (true,true),z.testBit 0=true := by decide +kernel

theorem silentCheck (h : positive p=false) :
    ∀z∈frame (stop p) p,z%2^11∈Canal.safe ((11+stop p)%13) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> first | decide +kernel | contradiction

theorem length (p : Data) : 8≤stop p := by
  unfold stop
  split <;> first | decide | split <;> decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Two
