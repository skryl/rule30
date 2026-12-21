import Rule30.ComplexityThirtyEntrance
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadePins

/-!
A finite terminal for consuming an unbounded live count. The field
changes as the quiet periods arrive. Its last several reference states
are sufficient to certify a fixed set of output dates.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 65536

namespace Field.Pair.Prime.SixPulse.Command.Cutoff
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Horizon

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

/-- A terminal is indexed by the number of quiet periods still due.
Its raw word need not be fixed by a period. -/
structure Terminal where
  width : Nat
  phase : Nat
  spare : Nat
  cells : Nat → Nat

def shift (w : Nat) : Nat → Nat → Nat → Nat
  | 0,_,z => z
  | t+1,q,z => shift w t (q >>> 2) (masked w z (q%4))

variable {w z u : Nat} {c : Terminal}

theorem shift_ok (hw : 2≤w) (h : Horizon.Seen x n t u)
    (e : Window x n w z.testBit) :
    Window (steps x t) n w (shift w t u z).testBit := by
  induction t generalizing x u z with
  | zero => exact e
  | succ t ih =>
    rw [Horizon.Seen] at h
    have p := Horizon.forward e hw
    rw [h.1] at p
    rw [shift,show t+1=1+t by omega,steps_add]
    exact ih h.2 p

namespace Terminal

def periods (c : Terminal) (k : Nat) := k+c.spare
def ticks (c : Terminal) (k : Nat) := 12*c.periods k+c.phase
def sample (c : Terminal) (i : Nat) :=
  shift c.width (12*i+c.phase) Thirty.marker (c.cells i)
def idle (c : Terminal) :=
  shift c.width c.phase (Thirty.pulse 1) (c.cells 0)
def marches (c : Terminal) (i : Nat) :=
  shift c.width 12 (Thirty.pulse 1) (c.cells (i+1)) == c.cells i

structure Works (c : Terminal) (k : Nat) : Prop where
  wide : 2≤c.width
  short : c.phase≤12
  safe : c.ticks k≤2100
  quiet : ∀i<c.periods k,c.marches i=true

theorem Works.shorten (h : c.Works k) (e : l≤k) : c.Works l := by
  refine ⟨h.wide,h.short,?_,fun i v => h.quiet i ?_⟩
  · have q := h.safe
    unfold ticks periods at *
    omega
  unfold periods at *
  omega

theorem Works.advance (a : c.Works k) (h : Distance x n i) (l : i+j≤c.periods k)
    (e : Window x n c.width (c.cells (i+j)).testBit) :
    Window (steps x (12*i)) n c.width (c.cells j).testBit := by
  induction i generalizing x with
  | zero => simpa using e
  | succ i ih =>
    rw [Nat.succ_add] at e
    rw [Nat.add_comm i] at h
    have q := shift_ok a.wide ((Thirty.seen _ _ _).mpr h.split.1) e
    rw [show 12*1=12 by rfl,beq_iff_eq.mp (a.quiet (i+j) (by omega))] at q
    rw [Nat.add_comm i,Nat.mul_add,steps_add]
    exact ih h.split.2 (by omega) q

end Terminal

end Field.Pair.Prime.SixPulse.Command.Cutoff
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
