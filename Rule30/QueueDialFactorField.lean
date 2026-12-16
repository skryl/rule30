import Rule30.QueueDialFactorPhase

/-! A blank field with a literal table followed by the complete input record. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Factor
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000
open Portal (Test)
local notation "vote" => ForwardLoom.Bobbin.Dispatch.parity
local notation "FT" => QueueVeto.FuseTrack.Trial

variable (P : Word)
def train := Flare.Focus.train P
def stride := (train P).period
def edge (n : Nat) : Int := -2*↑(stride P*n)

theorem period : 0<stride P := (train P).active

theorem visible (n : Nat) :
    Center.Edge (frame (train P).seed (stride P*n)) (edge P n) := by
  let t := stride P*n
  have h : Center.Edge (run (train P).seed t) (0-↑t) := (train P).start.after t
  constructor
  · rw [frame,show edge P n+↑(stride P*n)=0-↑t by unfold edge t;omega]
    exact h.1
  intro i l
  rw [frame]
  exact h.2 _ (by unfold edge at l;unfold t;omega)

def clock : Clock where
  x := (train P).seed
  P := stride P
  d := 1
  E := 0
  B j := 1+2*(stride P*2^j)
  H i l := (train P).ready i (show (0:Int)≤i by omega)
  L j := by
    have a := Nat.mul_pos (period P) (Nat.two_pow_pos j)
    rw [show (1:Int)-↑(1+2*(stride P*2^j):Nat)=edge P (2^j) by unfold edge;omega,
        (visible P (2^j)).1,(train P).start.2 _ (show edge P (2^j)<0 by unfold edge;omega)]
    decide


theorem header (i : Nat) (h : i<P.length) : (clock P).x (1+↑i)=P[i] := by
  change HeadSplit.header P.length (Watched.pack P) (1+↑i)=P[i]
  rw [HeadSplit.header,if_neg (by omega),if_pos (by omega),
      show (1+↑i-(1:Int)).toNat=i by omega,Watched.pack_bit,
      List.getElem?_eq_getElem h]
  rfl

theorem west (j : Nat) : (clock P).tap j<0 := by
  apply Int.lt_of_not_ge
  intro l
  apply ((clock P).change j).1
  change frame (train P).seed (stride P*2^j) _=(train P).seed _
  induction (2^j) with
  | zero => rw [Nat.mul_zero,Ruler.origin]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,Ruler.add]
    exact (Ruler.same (train P).ready _ _ l).trans ih

theorem room (j : Nat) : (clock P).tap j+↑j<0 := by
  induction j with
  | zero => simpa using west P 0
  | succ j ih => have := (clock P).decrease j;omega

theorem pulse (j q : Nat) :
    (clock P).row (half j*q) ((clock P).tap (j+1))=decide (q%2=1) := by
  have z := (clock P).stride 0 (j+1) q
  have l : (clock P).x ((clock P).tap (j+1))=false := (train P).start.2 _ (west P _)
  rw [Nat.zero_add,Clock.zero,l,Bool.false_xor] at z
  exact z

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Factor
