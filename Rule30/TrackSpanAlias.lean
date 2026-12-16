import Rule30.TrackSpanCounter

namespace Rule30.TrackSignal.Span
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock raw shape)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! The moving-frame origin shares future *whole rows* between
inputs. No event at arbitrary times on these rows, even with the
entire future to inspect, can replace the walk on all Track inputs.
This argument does not transfer to fixed laboratory coordinates. -/

variable (P : Word)

theorem later (a b d : Nat) (h : a+d≤b) :
    ∃t,d≤t ∧ frame ((clock P).row a) t=(clock P).row b := by
  refine ⟨(clock P).P*(b-a),?_,?_⟩
  · exact Nat.le_trans (by omega : d≤b-a) (Nat.le_mul_of_pos_left _ (period P))
  rw [←Clock.add,Nat.add_sub_of_le (by omega)]

theorem alias (w : Word) (d : Nat) :
    ∃t,d≤t ∧ Action P (frame ((code P).row w) t) none := by
  let j := age 0 w+d
  have a : j≤age j [] := by
    rw [age,Queue.Binary.body]
    have := Nat.lt_two_pow_self (n:=j)
    omega
  obtain ⟨t,l,h⟩ := later P _ _ _ a
  exact ⟨t,l,by rw [encoded,h,finish]⟩

theorem large (w : Word) : w.length≤age 0 (Weave.input w) := by
  have l := (Queue.Binary.bounds (Weave.input w)).1
  have v := Nat.lt_two_pow_self (n:=(Weave.input w).length)
  rw [Weave.length] at v l
  rw [age,Nat.pow_zero,Nat.one_mul]
  omega

def Occurs (event : Row → Prop) (x : Row) := ∃t,event (frame x t)

theorem unavoidable (w : Word) (d : Nat) :
    ∃t,d≤t ∧ Report P (frame ((code P).row w) t) := by
  let n := age 0 w+d
  have g := large (List.replicate n false)
  rw [List.length_replicate] at g
  obtain ⟨t,l,h⟩ := later P _ _ _ g
  refine ⟨t,l,?_⟩
  rw [encoded,h,←encoded,report]
  exact Track.zero P n

theorem impossible (w : Word) (l : ¬Weave.Stops (Track.machine P).compile (false,w))
    (event : Row → Prop) :
    ¬∀v,Occurs event ((code P).row (Weave.input v)) ↔
      Weave.Stops (Track.machine P).compile (false,v) := by
  intro e
  let n := age 0 (Weave.input w)+0
  have g := large (List.replicate n false)
  rw [List.length_replicate] at g
  obtain ⟨t,_,h⟩ := later P _ _ _ g
  obtain ⟨s,a⟩ := (e _).mpr (Track.zero P n)
  apply l
  apply (e w).mp
  exact ⟨t+s,by rw [Ruler.add,encoded,h,←encoded];exact a⟩

end Rule30.TrackSignal.Span
