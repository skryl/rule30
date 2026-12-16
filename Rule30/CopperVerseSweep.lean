import Rule30.CopperVerseLane

/-! The first compiled sweep has an exact length residue. Both counter orders have the same command number, strictly beyond the original input. -/
namespace Rule30.Copper.Verse
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

def depth := A.h+2
def count (a b : Nat) := 4*((word a b true).length/2^(depth+2))+1
def chosen (a b : Nat) := rank depth (count a b) (index a)

theorem stride : Lane.even.stride A.B=2^(depth+2) := by
  rw [Lane.stride,Track.Alphabet.B,depth,show A.h+2+2=A.h+1+3 by omega,Nat.pow_add 2 (A.h+1) 3]
  exact Nat.mul_comm _ _
theorem offset : Lane.even.offset A.B=2^(depth+1) := by
  rw [Lane.offset,Track.Alphabet.B,depth,show A.h+2+1=A.h+1+2 by omega,Nat.pow_add 2 (A.h+1) 2]
  exact Nat.mul_comm _ _

variable {a b : Nat} (h : a<b) (v : Bool)
theorem modulus (a b : Nat) (v : Bool) :
    (word a b v).length%2^(depth+2)=2^depth := by
  have active : cells a b v≠[] := by rw [cells,pc,Track.Mirror.split];simp
  have first : Track.entry controller (cells a b v)=.even := by
    rw [cells,pc,Track.Mirror.split];rfl
  have hw : Track.Ready controller (cells a b v) :=
    (Script.Deck.correct Script.program (Script.initial Track.Mirror.program (pc a b v))).1 0 active
  obtain ⟨t,r,_⟩ := Track.trace controller ((Track.Latch.enlarge alphabet).extra controller)
    (Script.Deck.nonempty Script.program) hw (Track.initial active)
  rw [first] at r
  have d := Track.Latch.end_offset alphabet controller [] r
  have st : Lane.even.stride (Track.Latch.enlarge alphabet).B=2^(depth+2) := stride
  have os : Lane.even.offset (Track.Latch.enlarge alphabet).B=2^(depth+1) := offset
  rw [st,os] at d
  exact Track.finish_mod d

include h in
theorem size : (word a b v).length=2^depth*count a b := by
  rw [uniform h v,count,Nat.mul_succ,←Nat.mul_assoc,show 2^depth*4=2^(depth+2) by rw [Nat.pow_add],
    ←modulus a b true]
  exact (Nat.div_add_mod _ _).symm

include h in
theorem past : (tape a b v).length+3≤chosen a b := by
  rw [tape,Weave.length,size h v,chosen,rank,sweep]
  have t : 1≤count a b := Nat.succ_pos _
  have d : 2^depth*count a b=(2^depth-1)*count a b+count a b := by
    have e : 2^depth-1+1=2^depth := Nat.sub_add_cancel (Nat.two_pow_pos depth)
    have f := congrArg (· * count a b) e
    dsimp only at f
    rw [Nat.add_mul,Nat.one_mul] at f
    exact f.symm
  rw [Nat.mul_assoc 40]
  omega

def P := Track.Latch.Script.P
def machine := Track.Latch.Script.program
def step (a b : Nat) (v : Bool) := iterateSource CTS.next (source P (word a b v)) (chosen a b)

include h in
theorem decision : (step a b v).phase.val=5 ∧ (step a b v).tape.head?=some v := by
  have d := projected h v
  change (Track.pick (Lane.even.stride A.B) (Lane.even.offset A.B) _)[_]?=_ at d
  rw [stride,offset] at d
  exact fifth P _ _ _ _ _ (size h v) (by unfold count;omega) d

end Rule30.Copper.Verse
