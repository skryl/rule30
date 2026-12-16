import Rule30.TrackAriaAlarm

namespace Rule30.TrackAria
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000

open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave.Counter (Program)
open TrackDuet (Stop)

variable {e : Encoding} {Q w : Word} {H : Prop} (g : Latch.Emitter Q w H)
    (r : Fixed e)

include g in
theorem silence (n : ¬H) (k : Nat) :
    10<(line (Latch.table Q) (Weave.input w) k).length := by
  have a : 12≤(line (Latch.table Q) (Weave.input w) k).length :=
    Nat.le_trans (Nat.mul_le_mul_left 6 (Latch.Width.ongoing g n k))
      (Latch.Order.guarded Q w k).enough
  omega

include g in
theorem repeating (a : H) :
    ∃k,∀i,(line (Latch.table Q) (Weave.input w) (k+40*i)).length=8 := by
  obtain ⟨k,d⟩ := g.stable a
  refine ⟨k,fun i => ?_⟩
  change (iterateSource CTS.next (Latch.initial Q w) (k+40*i)).tape.length=8
  rw [(d i).1]
  rfl

include r g in
theorem detects (t : Nat) :
    showAfter (Latch.table Q) (e.row (Weave.input w)) t ↔ H := by
  constructor
  · intro b
    apply Classical.byContradiction
    intro n
    exact negative g.ongoing (r _) (silence g n) t b
  intro a
  obtain ⟨k,y⟩ := repeating g a
  exact positiveAfter g.ongoing (r _) t (k:=k+40*t) (by omega)
    (Nat.le_trans (Nat.le_of_eq (y t)) (by decide : 8≤10))

include r in
theorem samePin (t : Nat) :
    let P := Latch.table Q
    let x := e.row (Weave.input w)
    let n := (Weave.input w).length
    let f := screen P x n
    receive (signalTimes P x n) t=true →
      f t (-8)=false ∧ Strike.pin (f t) true (-8)=true ∧
      ∀j,j≠ -8 → Strike.pin (f t) true j=f t j := by
  intro P x n f a
  exact single (r _).1 a

variable {m : Nat} (p : Program (Fin m)) (c : Two.Config (Fin m))

include r in
theorem script (t : Nat) :
    showAfter Latch.Script.program (e.row (Latch.Script.tape p c)) t ↔
      Halts (Two.step p) (Two.stopped p) c :=
  detects (Latch.Script.correct p c) r t

include r in
theorem interpreter (t : Nat) :
    showAfter Latch.Fixed.program (e.row (Latch.Fixed.tape p c)) t ↔
      Halts (Two.step p) (Two.stopped p) c :=
  detects (Latch.Fixed.correct p c) r t

theorem assisted :
    ∃e : Encoding,Fixed e ∧
      ∀{m : Nat} (p : Program (Fin m)) (c : Two.Config (Fin m)) (t : Nat),
        showAfter Latch.Fixed.program (e.row (Latch.Fixed.tape p c)) t ↔
          Halts (Two.step p) (Two.stopped p) c := by
  obtain ⟨e,r⟩ := fixed
  exact ⟨e,r,fun p c t => interpreter r p c t⟩

end Rule30.TrackAria
