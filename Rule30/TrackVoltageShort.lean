import Rule30.TrackSpanAlias
import Rule30.DoubleRelayBobbinTrackTimingPhase
import Rule30.DoubleRelayBobbinTrackThree

namespace Rule30.TrackSignal.Beacon
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock raw shape)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Track (machine Approaches boundary Ends)
open Track.Timing (ten warning)

/-! A high on a ten-cell residual certifies the entire tape.
The proof uses only the record structure of Weave. -/

open Weave (Script middle)
open Track.Timing (sticky first_low_mod second_high)

theorem short (b : Bool) (v : Script) (w : Word)
    (h : (true::(List.replicate (5-b.toNat) false ++ middle v ++ Weave.input w)).length=10) :
    true::(List.replicate (5-b.toNat) false ++ middle v ++ Weave.input w)=ten := by
  rw [List.length_cons,List.length_append,List.length_append,List.length_replicate,
    Weave.cost_middle,Weave.length] at h
  have bw : w=[] := List.length_eq_zero_iff.mp (by cases b <;> simp at h <;> omega)
  have bv : v=[none] := by
    match v with
    | [] => rw [List.length_nil] at h;cases b <;> simp at h <;> omega
    | none::v =>
      rw [List.length_cons] at h
      have e : v=[] := List.length_eq_zero_iff.mp (by cases b <;> simp at h <;> omega)
      rw [e]
    | some x::v =>
      simp only [List.length_cons,List.filterMap_cons,id_eq] at h
      cases b <;> simp at h <;> omega
  rw [bw,bv] at h ⊢
  cases b
  · rfl
  simp at h

end Rule30.TrackSignal.Beacon
