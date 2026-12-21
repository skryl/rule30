import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCutoffOrbit

/-!
Explicit initial layout. All inverse preparation can move
past the passive blocks. Only the short variable field at the end
requires inversion under the common clock.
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

theorem rewound (w : List Tile) (s : Tape) (j : Nat) :
    reserve j (tape w s)=tape w (reserve j s) := by
  have h := Weight.waiting w (reserve j s) j
  rw [reserve,Repeat.packed] at h
  rw [←h,reserve,Repeat.unpacked]
  rfl

theorem series (j k : Nat) (s : Tape) : reserve j (reserve k s)=reserve (j+k) s := by
  have h : stack (j+k)=stack k++stack j := by
    rw [stack,stack,stack,Nat.add_comm j k,append_train]
  have p := Repeat.unpacked (stack (j+k)) (reserve j (reserve k s))
  rw [h,fill_append,reserve,reserve,Repeat.packed,Repeat.packed] at p
  unfold reserve
  rw [h]
  exact p.symm

def stockTiles (m : Nat) := plates m ++ (bridge ++ (Thirty.stem ++ Thirty.stretch))

theorem stockSize (m : Nat) : span (stockTiles m)=48*m+18886 := by
  simp only [stockTiles,span_append,plateSize,Thirty.shape.1]
  rfl

open Rule30.Complexity
open Positive (Pin)
open Cascade (Header)
variable {α : Type}

namespace Kit

variable {w : Kit α}

def reserveBits (w : Kit α) := reserve (w.fee+976) (w.terminal.launch w.cutoff)
def port (w : Kit α) := fillTrace Switch.two w.reserveBits

theorem normal (w : Kit α) : w.stock=tape (stockTiles w.pads) w.reserveBits := by
  rw [stock,Terminal.stock,install,Thirty.entrance,Thirty.preload,
    rewound,series,rewound,series,
    show w.fee+3+33+940=w.fee+976 by omega,
    stockTiles,tape_append,tape_append,tape_append]
  rfl

theorem pin (w : Kit α) (i : Nat) : w.load (w.margin+i)=w.port i := by
  rw [load,w.normal,Switch.shifted,margin,←stockSize]
  exact congrFun (Switch.load_tail _ _) i

theorem fixed (w : Kit α) (i : Nat) (l : i<w.margin) :
    w.load i=Switch.load (stockTiles w.pads) Switch.zero i := by
  rw [load,w.normal,Switch.shifted]
  exact Switch.load_early _ _ _ _ (by rw [stockSize];exact l)

end Kit

end Field.Pair.Prime.SixPulse.Command.Cutoff
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
