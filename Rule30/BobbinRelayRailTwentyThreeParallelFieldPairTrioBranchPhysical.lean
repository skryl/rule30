import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioBranchStock

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Every legal program and initial count is a finite replacement
on one fixed pair of periodic backgrounds. The bit read in an
instruction and the endless idle zero reports are actual cells
on that single Rule 30 orbit, at scheduled moving sites.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Branch
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane

variable {N : Nat} {a : Op N} {v w : List (Op N)}

def install (i : Nat) (v : List (Op N)) : Row := fun z =>
  RingScan.row (board i v) (-(limit i v : Int)+z)

def background (z : Int) := if z≤0 then Echo.stock (-z).toNat else false

theorem finite (l : legal v i) (z : Int) (h : z≤0 ∨ (limit i v : Int)<z) :
    install i v z=background z := by
  rw [install,RingScan.row,background]
  rcases h with h|h
  · rw [if_pos h,if_neg (by omega),←tail l,drop,
      show (-(-(limit i v : Int)+z)).toNat=limit i v+(-z).toNat by omega]
  · rw [if_pos (by omega),if_neg (by omega)]

theorem west (z : Int) (h : z≤0) : background (z-632)=background z := by
  rw [background,background,if_pos (by omega),if_pos h,
    show (-(z-632)).toNat=(-z).toNat+632 by omega,Echo.period]

def site (i : Nat) (v : List (Op N)) (t r : Nat) : Int := (limit i v : Int)+t-r

private theorem relocate (y : Row) (s : Int) (t : Nat) (j : Int) :
    Rule30.run y t (s+j)=Rule30.run (fun z => y (s+z)) t j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,show s+j-1=s+(j-1) by omega,
      show s+j+1=s+(j+1) by omega,ih,ih,ih]

theorem physical (i : Nat) (v : List (Op N)) (t r : Nat) :
    Rule30.run (install i v) t (site i v t r)=steps (board i v) t r := by
  unfold install
  rw [←relocate,site,show -(limit i v : Int)+(↑(limit i v)+↑t-↑r)=↑t-↑r by omega]
  simpa only [atTime,Cascade.frame,Int.zero_add] using congrFun (run_eq (board i v) t) r

theorem pin (l : legal (v++a::w) i) :
    let t := time i v+216
    let r := place i v+278
    Rule30.run (install i (v++a::w)) t (site i (v++a::w) t r)=a.bit (result v i) := by
  obtain ⟨h,d⟩ := beginRun i (pack (v++a::w) Echo.stock)
  dsimp only
  rw [physical,time,board,Nat.add_assoc,steps_add]
  exact signal (by unfold port;omega) h d l

theorem reports (l : legal v i) (k : Nat) :
    let t := time i v+408*k+216
    let r := place i v+632*k+278
    Rule30.run (install i v) t (site i v t r)=decide (result v i=0) := by
  obtain ⟨h,d⟩ := finish l
  dsimp only
  rw [physical,Nat.add_assoc,steps_add]
  exact (idle (by unfold place port;omega) h d k).2.2

end Branch

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
