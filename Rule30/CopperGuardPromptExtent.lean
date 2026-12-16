import Rule30.CopperGuardPromptReturn
import Rule30.DoubleRelayBobbinTrackThree
/-!
The first generation writes twelve cells per input record. This
bounds the distance from initial data to the terminal packets
without using an upper bound on the future run.
-/
namespace Rule30.Copper.GuardPrompt
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime

open Track (machine boundary)
open Track.Fixed (source)

theorem first (P w : Word) :
    (Weave.middle (Weave.stream (machine P).compile (false,w))).length=12*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [Weave.middle,Weave.stream,List.flatMap_cons,List.flatMap_append,
      List.length_append,List.length_cons] at ih ⊢
    rw [ih,Nat.mul_succ,Nat.add_comm]
    cases b <;> rfl

theorem mass (P w : Word) (j : Nat)
    (h : CTS.halted (iterateSource CTS.next (boundary P w) j)) :
    20*w.length≤j := by
  have a := Track.remaining _ h (8*w.length)
  rw [boundary,Weave.middleAt] at a
  change (Weave.middle (Weave.stream (machine P).compile (false,w))).length≤j-8*w.length at a
  rw [first] at a
  omega

theorem elapsed_lower (P w : Word) (j : Nat)
    (h : CTS.halted (state (Track.Shape.table P) (Weave.input w) j)) :
    20*w.length≤j := by
  apply mass P w j
  rw [boundary,Track.Shape.start]
  exact h

variable (x y : Nat)

def data := Track.Fixed.raw compare (start x y)

theorem records : (tape x y).length=8*(data x y).length := Weave.length _

theorem many : x+64≤(tape x y).length := by
  induction x with
  | zero =>
    let n := Universal.number compare (start 0 y)
    change 0+64≤(Track.Binary.input Universal.program ⟨Universal.entry,n,0⟩).length
    rw [Universal.binary_input]
    omega
  | succ x ih =>
    have l : (tape x y).length<(tape (x+1) y).length :=
      size (power (Universal.data compare) x y 0) (growth _ _ _ _ 0)
    omega

theorem late (j : Nat) (h : CTS.halted (queue x y (j+30))) :
    (tape x y).length+x+3≤j := by
  have e : tape x y=Weave.input (data x y) := rfl
  rw [queue,e] at h
  have a := elapsed_lower Track.Fixed.P (data x y) (j+30) h
  have b := many x y
  rw [records] at b ⊢
  omega

theorem live_to {j k : Nat}
    (e : Track.Ends (CTS.initial source (tape x y)) k) (l : j≤k) : active x y j :=
  fun i b a => Nat.not_le_of_gt (Nat.lt_of_lt_of_le b l) ((e i).mp a)

end Rule30.Copper.GuardPrompt
