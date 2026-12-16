import Rule30.CopperFugueAlarm

/-! The word addresses are finite but exponential. A common spacing puts the stationary decision later than the proof gate, during the actual terminal write on sufficiently long valid transcripts. -/
namespace Rule30.Copper.Fugue
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding clock base
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Dial
open Queue.Flare
open Mill (base trace double)
open Mill.Socket (Hit Quiet deadline)
open Queue.Flare.Drift.Meet (station)
open Pulse (Word)
open Ruler (frame)
open Track.Latch (initial seed table Emitter)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Loom (address fires)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

theorem address_bound (w : Word) : address w<2^(w.length+1) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [address,List.length_cons,Nat.pow_succ 2 (w.length+1)]
    cases b <;> simp [Bool.toNat] <;> omega

variable (P u : Word) (x : Ticket)

theorem power : 2^rank x≤unit P u x :=
  Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

theorem volume : address (left x)<512*unit P u x := by
  have g := address_bound (left x)
  rw [left,List.length_append,size,show terminal.length=8 from rfl,←rank,
    Nat.add_assoc,Nat.pow_add,Nat.mul_comm] at g
  exact Nat.lt_of_lt_of_le g (Nat.mul_le_mul_left 512 (power P u x))

theorem range :
    517*unit P u x+1<deadlineAt P u x ∧ deadlineAt P u x<2099205*unit P u x := by
  have g := volume P u x
  have a : 0<unit P u x := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (power P u x)
  unfold deadlineAt moment deadline A Queue.Flare.Drift.Meet.station
  omega

def long := u.length+3≤rank x

theorem budget (h : long u x) : Seal.period (table P) u*age 0 u≤unit P u x := by
  apply Nat.mul_le_mul_left
  rw [age,Nat.pow_zero,Nat.one_mul]
  exact Nat.le_trans (Nat.le_of_lt (Verse.bound u (Nat.le_refl _))) (Nat.pow_le_pow_right (by decide) h)

theorem atTime {i n : Nat} (l : live (table P) u i)
    (g : age i (state (table P) u i).tape=n*2^rank x) :
    Seal.period (table P) u*age 0 u+(install P u x).visit i=n*unit P u x := by
  have f : age 0 u+Queue.Binary.elapsed (table P) u i=n*2^rank x :=
    ((Queue.Binary.reaches (c:=(install P u x).runner) rfl l).2.1).trans g
  change _+Seal.period (table P) u*Queue.Binary.elapsed (table P) u i=_
  rw [←Nat.mul_add,f,Nat.mul_left_comm]
  rfl

end Rule30.Copper.Fugue
