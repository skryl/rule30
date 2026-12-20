import Rule30.GridRevisitClockRailParityCrossCell
import Rule30.GridRevisitClockRailParityCrossPassAhead
import Rule30.GridRevisitClockRailParityCrossPassBehind
import Rule30.GridRevisitClockRailParityCrossPassZeroFront
import Rule30.GridRevisitClockRailParityCrossPassZeroRear
import Rule30.GridRevisitClockRailParityCrossPassMoreFront
import Rule30.GridRevisitClockRailParityCrossPassMoreRear

/-!
The two-ended test adds one rear pulse exactly when the rear is
positive. The recovered rear is zero precisely in the zero branch.
Both markers and the full front are carried to the same interface.
The inverse reference time is 214 ticks earlier.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross.Pass
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 22000

def pre : End := ⟨source,trail,lead,533⟩
def mid : End := ⟨gateClock,pastGate,lead,621⟩
def post : End := ⟨terminal,trailer,Turn.lead false,1314⟩
def recent := train terminal [] 8 ++ residual

theorem first : PathCheck (origin 0) pre stock 772 5 := by
  refine ⟨fixed,?_,?_⟩
  · intro x n j h v
    exact verified BehindPath.proof h v
  intro x n i hn h v
  exact Primed.advance (k:=i) hn AheadPath.proof h v

def credit (b : Bool) := if b then 9 else 8

theorem second (b : Bool) : PathCheck mid post (bits b) 1018 (credit b) := by
  refine ⟨steadyBits b,?_,?_⟩
  · intro x n j h v
    cases b
    · exact verified ZeroRear.proof h v
    · exact verified MoreRear.proof h v
  intro x n i hn h v
  change Primed x n gateClock (15*i+621) lead at h
  rw [show 15*i+621=15*(i+1)+606 by omega] at h
  change Primed x (n+1018) terminal (15*i+1314) (Turn.lead false)
  rw [show 15*i+1314=15*(i+1)+606+693 by omega]
  cases b
  · exact Primed.advance hn ZeroFront.proof h v
  · exact Primed.advance hn MoreFront.proof h v

def cell : Cell where
  width := 772
  length := 1018
  first := stock
  second := bits
  before := early
  after := recent
  pre := pre
  middle := mid
  post := post
  beginGain := 5
  middleGain := credit
  endGain := 8
  incoming := first
  start := ⟨rfl,rfl,rfl,rfl,by decide +kernel,rfl⟩
  into := second
  increase := 96
  finish := ⟨rfl,rfl,rfl,rfl,by decide +kernel,rfl⟩
  next := fun j => j+(j != 0).toNat
  rule := by intro j; cases j <;> simp [credit,Bool.toNat] <;> omega
  long := by decide
  swap := by decide
  low := by decide
  high := by decide
  quiet := rfl
  sounding := rfl

theorem transfer {x s : Tape} {n i j : Nat} (hn : 2≤n) (h : cell.Ready x n i j s) :
    let y := passes (steps x 1) 126
    Opposed.Joint y (n+1790) (i+96+1) (j+(j != 0).toNat) false ∧
    drop y (n+1790)=Repeat.unscan recent s := cell.result hn h

end Rule30.Grid.Revisit.ClockRail.Parity.Cross.Pass
