import Rule30.QueueVetoFuseTrackGridRetry

/-! The paired family exists at every scale. Only one original
letter must differ. This does not bound the difference between
the two installed western strips. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same inspect interior)
open Queue.Flare.Mill (slide slideRun)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 8192
set_option Elab.async false
namespace Grid
open Track (machine thin)
open Track.Timing (ten sticky)
open Queue.Flare.Focus.Path (live)

def source (m : Nat) (b : Bool) : Word :=
  List.ofFn fun i : Fin (2^m*5) => b && decide (i.val=2^m*2)

variable (m : Nat) (b : Bool)

theorem concrete : Good m b (source m b) := by
  refine ⟨List.length_ofFn,?_⟩
  intro i
  have v := Nat.two_pow_pos m
  have l : 2^m*i.val<(source m b).length := by
    rw [source,List.length_ofFn]
    exact Nat.mul_lt_mul_of_pos_left i.isLt v
  rw [List.getElem?_eq_getElem l]
  simp only [source,List.getElem_ofFn]
  have t : ∀ i : Fin 5, (block b)[i.val]?=some (b && decide (i.val=2)) := by
    cases b <;> decide
  have d : 2^m*i.val=2^m*2 ↔ i.val=2 :=
    ⟨Nat.eq_of_mul_eq_mul_left v,fun e => by rw [e]⟩
  simp only [t,d]

theorem common (i : Nat) (l : i≠2^m*2) :
    (source m b)[i]?=(source m (!b))[i]? := by
  by_cases h : i<2^m*5
  · simp [source,List.getElem?_eq_getElem,h,l]
  simp [source,List.getElem?_eq_none,Nat.le_of_not_gt h]

theorem changed : (source m b)[2^m*2]?=some b :=
  (concrete m b).2 ⟨2,by decide⟩

theorem both :
    let w := source m b
    run (board w).seed (early w) (point w)=true ∧
    (∃ t,FuseLine.pulse ((code board).row w) 0 t) ↔ b=false := by
  dsimp only
  rw [exact (concrete m b),selected (concrete m b)]
  exact ⟨And.right,fun e => ⟨trueHigh (concrete m b),e⟩⟩

end Grid
end Rule30.QueueVeto.FuseTrack
