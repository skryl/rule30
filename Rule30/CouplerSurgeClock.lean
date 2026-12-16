import Rule30.CouplerSurge

/-! On the unchanged Queue, every genuine marker command
selects one phase of an indefinite family of clearances. -/
namespace Rule30.Coupler.Surge
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (machine)
open Rotor.Front.Pair.Compass
open Queue (Panel panel launch)
open Queue.Flare.Focus.Path (elapsed reaches)
open Weave.QueueRun (seed)
open Return (prog atStep)
open Beacon (Fires tap)
open HeadContact (Clear)
set_option maxHeartbeats 320000
set_option maxRecDepth 6200
set_option Elab.async false

variable {P u : Word} {j : Nat} {b : Bool}

def rank (j : Nat) := 3*j+1
def plate (P : Word) := panel (prog P)
def scale (j : Nat) := 2^(3*j+3)
def mark (P u : Word) (j : Nat) :=
  elapsed (prog P) (Weave.input u) j+Queue.skip (3*j) false
def tick (P u : Word) (j n : Nat) := (plate P).P*(mark P u j+scale j*n)
def base (P u : Word) := seed (machine P) u
def board (P u : Word) (j n : Nat) := Ruler.frame (base P u) (tick P u j n)
def bias (j : Nat) (b : Bool) := if b then 2^(rank j) else 0

theorem plan (r : Nat) (b : Bool) (v : Word) :
    launch (3*r) (b::v)+Queue.skip (3*r) false=
      scale r*(Queue.body v+1)+bias r b := by
  have z := Queue.pop (3*r) b v
  rw [Queue.formula (3*r+3)] at z
  unfold scale bias rank
  cases b
  · rw [if_neg (by decide),Nat.add_zero];exact z
  rw [if_pos rfl,←z,Queue.skip,Queue.skip];simp [Nat.add_assoc]

theorem aligned (f : Fires P u j b) (n : Nat) :
    ∃m, board P u j n=(plate P).stream (scale j*(m+n)+bias j b) ∧
      launch 0 (Weave.input u)+mark P u j=scale j*m+bias j b := by
  obtain ⟨v,e,_⟩ := f.2.2
  have x : launch 0 (Weave.input u)+elapsed (prog P) (Weave.input u) j=
      launch (3*j) (atStep P u j) :=
    (reaches (k:=j) (p:=prog P) (w:=Weave.input u)
        (fun i h => f.1 i (Nat.lt_succ_of_lt h))).2
  have t : launch 0 (Weave.input u)+mark P u j=scale j*(Queue.body v+1)+bias j b := by
    rw [mark,←Nat.add_assoc,x,e,plan]
  refine ⟨_,?_,t⟩
  change (plate P).after ((Queue.code (prog P)).row (Weave.input u)) (mark P u j+scale j*n)=_
  rw [Queue.encoded,Queue.install,Panel.deck]
  change (plate P).after ((plate P).stream _) _=_
  rw [Panel.clock,←Nat.add_assoc,t,Nat.mul_add (scale j) (Queue.body v+1)]
  rw [Nat.add_right_comm]

theorem release (f : Fires P u j false) (n : Nat) :
    (plate P).clear (rank j+2) (board P u j n)=true := by
  obtain ⟨m,a,_⟩ := aligned f n
  rw [a,bias,if_neg (by decide),Nat.add_zero,Panel.reset]
  exact Nat.dvd_mul_right ..

theorem block (f : Fires P u j true) (n : Nat) :
    (plate P).touch (board P u j n) (rank j) := by
  obtain ⟨m,a,_⟩ := aligned f n
  have p : scale j=2^(rank j)*4 := by exact Nat.pow_add 2 (rank j) 2
  rw [a,bias,if_pos rfl,p,Nat.mul_assoc,
    show 4*(m+n)=2*(2*(m+n)) by omega,←Nat.mul_succ]
  exact (plate P).tagged ..

end Rule30.Coupler.Surge
