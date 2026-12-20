import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatDualPads
import Rule30.LampStopBorrowToggleContactOctetRun

/-!
One orbit supplies a stationary control input and a moving eight-state
register at every visit up to and including the actual arriving q2.
The initial charge may be arbitrarily large.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual
open Ruler (frame)
open Packet (Has)
open Zero (Pending)
open Guard (nominal)
open LampStop.Borrow.Toggle
set_option maxHeartbeats 1400000
set_option maxRecDepth 4100

def tick (T k : Nat) := nominal T+144+12288*k
def spot (k : Nat) : Int := 5+↑(12288*k:Nat)
def digit (k : Nat) : Guard.Octet.Data := ⟨(2+3*k)%8,by omega⟩
def high (n k : Nat) (v : Bool) := !(decide (k=n) && !v)
def packet (n k : Nat) (v : Bool) := Guard.Octet.output (high n k v) true (digit k)
def state (x : Row) (i : Int) :=
  4*(x i).toNat+2*(x (i+1)).toNat+(x (i+3)).toNat

structure Journey (x y : Row) (T n : Nat) (v : Bool) : Prop where
  land : Contact.Landed x y (answer n v) (date T)
  strips : ∀ k, k≤n → Has (Rule30.run x (tick T k)) (spot k) 5 (packet n k v)

variable {x y : Row} {j : Int} {n T k : Nat} {v : Bool}

theorem convert (n k : Nat) (v : Bool) :
    Guard.Octet.output (Guard.Stride.output true (decide (k=n)) v) true
      (Guard.Octet.runReg true true 2 k) = packet n k v := by
  have u : Guard.Octet.runReg true true 2 k=digit k := by
    apply Fin.ext
    rw [Guard.Octet.sum]
    rfl
  have w : Guard.Stride.output true (decide (k=n)) v=high n k v := by
    unfold Guard.Stride.output high
    cases decide (k=n) <;> cases v <;> rfl
  rw [u,w,packet]

theorem both (h : Pending x j (T+wait (128*n) v) true) (a : 12∣T) (y : Row) :
    Journey (entry x y j T) y T n v := by
  obtain ⟨u,_,p⟩ := land h a y
  rw [answer,show decide (128*n=0)=decide (n=0) by simp;omega] at p
  refine ⟨p,?_⟩
  intro k l
  have r := Guard.Octet.seen (b:=true) (d:=true) (q:=2) u.1 u.2 l
  rw [convert] at r
  exact fiveSites r

theorem raw (q : Guard.Octet.Data) (b : Bool) :
    let r := Guard.Octet.output b true q
    4*(r.testBit 0).toNat+2*(r.testBit 1).toNat+(r.testBit 3).toNat=q.val ∧
    r.testBit 2=true ∧ r.testBit 4=b := by
  revert q b
  decide +kernel

theorem Journey.read (h : Journey x y T n v) (l : k≤n) :
    let z := Rule30.run x (tick T k)
    state z (spot k)=(2+3*k)%8 ∧ z (spot k+2)=true ∧ z (spot k+4)=high n k v := by
  dsimp only [state]
  have q := h.strips k l
  have f := q 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at f
  erw [←f,←q 1 (by decide),←q 3 (by decide),←q 2 (by decide),←q 4 (by decide)]
  exact raw _ _

def board (y : Row) (n : Nat) (v : Bool) := entry (train 56 (1024*n+v.toNat)) y 56 0

theorem standalone (y : Row) (n : Nat) (v : Bool) : Journey (board y n v) y 0 n v := by
  rw [board,show 1024*n=8*(128*n) by omega]
  exact both (input 56 (128*n) v) (by decide) y

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual
