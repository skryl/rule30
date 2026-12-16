import Rule30.DoubleRelayBobbinTrackSoloMoorRun

/-! Every installation now shares the literal same western edge and a common initial tape through log base two of the panel period. That entire left-moving half-line remains identical for all time. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace Moor
open Drift (pack wait offset Allowed seen sentinel data)
open Locator.Probe (east field)
open Retry.Sparse hiding answer prior date

open Carrier (Agree ray)
open Clock (Root Returns)

/-- Same western coordinate for all input words with this address. -/
def west (p : CTS.Program) (u : Word) : Int :=
  -(↑(east p):Int)-↑((Queue.panel p).P*(pack u+2))-2

def board (p : CTS.Program) (u w : Word) := Drift.row p (delay u w) w

variable {p : CTS.Program} {u w v : Word} {i : Int} {k : Nat}

theorem span (p : CTS.Program) (h : Fits u w) :
    west p u = -↑(offset p (delay u w))-2*↑(Queue.stamp p w) := by
  have b := Nat.sub_add_cancel h
  have a := congrArg ((Queue.panel p).P * ·) b
  dsimp only at a
  rw [Nat.mul_add,Nat.mul_left_comm] at a
  rw [west,offset,wait,delay,Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul,
    Nat.mul_add _ _ 2,Nat.mul_add (Queue.panel p).P (Queue.body w) 1,Nat.mul_one,Nat.mul_two]
  omega

theorem layout (p : CTS.Program) (h : Fits u w) (i : Int) :
    board p u w i=ray (Origin.core p) (Queue.stamp p w) (i-west p u) := by
  rw [span p h,board,Drift.row,field,Origin.place,Queue.encoded,Queue.prepared,
    Ruler.frame,Carrier.ray]
  change run (Origin.core p) _ _=run _ _ _
  congr 1
  omega

theorem edge (p : CTS.Program) (h : Fits u w) :
    Center.Edge (board p u w) (west p u) := by
  have a := (Locator.rooted p).after (Queue.stamp p w)
  exact ⟨by rw [layout p h,Int.sub_self];exact a.high,
    fun i l => by rw [layout p h];exact a.blank _ (by omega)⟩

/-- Every extra western ray can take a full period to settle, then
it can at most double that period. -/
theorem double {x : Row} {i : Int} {s t : Nat} (h : Returns x i s t) :
    Returns x (i+1) (s+t) (t+t) := by
  have old : Returns x i s (t+t) := by simpa [Nat.mul_two] using h.times 2
  by_cases a : ray x (s+t) (i+1)=ray x s (i+1)
  · have v := ((h.extend a).later (Nat.le_add_right s t)).times 2
    simpa [Nat.mul_two] using v
  by_cases b : ray x (s+t+t) (i+1)=ray x (s+t) (i+1)
  · have v := ((h.later (Nat.le_add_right s t)).extend b).times 2
    simpa [Nat.mul_two] using v
  apply Clock.Returns.later _ (Nat.le_add_right s t)
  apply old.extend
  rw [←Nat.add_assoc]
  exact (show ∀x y z : Bool,y≠x → z≠y → z=x by decide) _ _ _ a b

theorem steady {x : Row} (h : Root x) (k : Nat) :
    Returns x k (2^k) (2^k) := by
  induction k with
  | zero => exact (h.initial 1).later (by decide)
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two,Int.natCast_succ]
    exact double ih

def width (p : CTS.Program) := ((Queue.data p).length+2-3)+5

theorem period (p : CTS.Program) : (Queue.panel p).P=2^width p := by
  change 2*2^((Queue.data p).length+2-3)*2^4=2^(((Queue.data p).length+2-3)+5)
  rw [Nat.pow_add,Nat.mul_comm 2,Nat.mul_assoc]

theorem tape (p : CTS.Program) (h : Fits u w) :
    Agree (west p u+↑(width p)) (board p u w)
      (fun i => ray (Origin.core p) ((Queue.panel p).P+1) (i-west p u)) := by
  have b := steady (Locator.rooted p) (width p)
  rw [←period p] at b
  have t := (b.later (Nat.le_add_right (Queue.panel p).P 1)).times (Queue.body w)
  intro i l
  rw [layout p h,Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.mul_one,
    Nat.add_comm _ (Queue.panel p).P,Nat.add_right_comm]
  exact t _ (by omega)

theorem common (p : CTS.Program) (h : Fits u w) (e : Fits u v) (t : Nat) :
    Agree (west p u+↑(width p)) (ray (board p u w) t) (ray (board p u v) t) :=
  Agree.after (fun i l => (tape p h i l).trans (tape p e i l).symm) t

end Moor

end Rule30.DoubleRelay.Bobbin.Track.Solo
