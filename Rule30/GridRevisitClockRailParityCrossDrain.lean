import Rule30.GridRevisitClockRailParityCrossCell
import Rule30.GridRevisitClockRailParityCrossDrainAhead
import Rule30.GridRevisitClockRailParityCrossDrainBehind
import Rule30.GridRevisitClockRailParityCrossDrainZeroFront
import Rule30.GridRevisitClockRailParityCrossDrainZeroRear
import Rule30.GridRevisitClockRailParityCrossDrainMoreFront
import Rule30.GridRevisitClockRailParityCrossDrainMoreRear

/-!
The two-ended test removes one pulse exactly when the rear is
positive. The recovered rear is zero for either zero or one.
Both markers and the full front are carried to the same interface.
The inverse reference time is 303 ticks earlier.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross.Drain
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

def pre : End := ⟨source,trail,lead,701⟩
def mid : End := ⟨gateClock,pastGate,lead,801⟩
def post : End := ⟨terminal,trailer,Turn.lead false,1792⟩
def recent := train terminal [] 13 ++ residual

theorem first : PathCheck (origin 0) pre stock 1024 6 := by
  refine ⟨fixed,?_,?_⟩
  · intro x n j h v
    exact verified BehindPath.proof h v
  intro x n i hn h v
  exact Primed.advance (k:=i) hn AheadPath.proof h v

def credit (b : Bool) := if b then 12 else 13

theorem second (b : Bool) : PathCheck mid post (bits b) 1461 (credit b) := by
  refine ⟨steadyBits b,?_,?_⟩
  · intro x n j h v
    cases b
    · exact verified ZeroRear.proof h v
    · exact verified MoreRear.proof h v
  intro x n i hn h v
  change Primed x n gateClock (15*i+801) lead at h
  rw [show 15*i+801=15*(i+1)+786 by omega] at h
  change Primed x (n+1461) terminal (15*i+1792) (Turn.lead false)
  rw [show 15*i+1792=15*(i+1)+786+991 by omega]
  cases b
  · exact Primed.advance hn ZeroFront.proof h v
  · exact Primed.advance hn MoreFront.proof h v

def cell : Cell where
  width := 1024
  length := 1461
  first := stock
  second := bits
  before := early
  after := recent
  pre := pre
  middle := mid
  post := post
  beginGain := 6
  middleGain := credit
  endGain := 13
  incoming := first
  start := ⟨rfl,rfl,rfl,rfl,by decide +kernel,rfl⟩
  into := second
  increase := 133
  finish := ⟨rfl,rfl,rfl,rfl,by decide +kernel,rfl⟩
  next := fun j => j-1
  rule := by intro j; cases j <;> simp [credit,Bool.toNat] <;> omega
  long := by decide
  swap := by decide
  low := by decide
  high := by decide
  quiet := rfl
  sounding := rfl

theorem transfer {x s : Tape} {n i j : Nat} (hn : 2≤n) (h : cell.Ready x n i j s) :
    let y := passes (steps x 1) 203
    Opposed.Joint y (n+2485) (i+133+1) (j-1) false ∧
    drop y (n+2485)=Repeat.unscan recent s := cell.result hn h

end Rule30.Grid.Revisit.ClockRail.Parity.Cross.Drain
