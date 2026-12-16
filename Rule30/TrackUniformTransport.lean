import Rule30.TrackUniformDelay

namespace Rule30.TrackUniform
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line cursor)
open ForwardLoom.Spur
open Latch (table)
open TrackTriplet (init first moment arm samples stream rest arrival pulses)
open TrackChime (adjust)
open TrackOrigin (board literal)
open Walker (Hands)
set_option Elab.async false

variable {P w u v : Word} {i j k d m n : Nat} {b : Bool} {H : Prop}

open TrackChime.Beat (Routed)

/-- The map is an existential witness for a change of time coordinate
in the proof. It is never used by the relay or the receiver. -/
theorem matching (h : Latch.Emitter P w H) (lag : Nat) :
    ∃f,Routed (pulses P w (adjust w)) (received P w lag) f := by
  classical
  let a := arrival P w (adjust w)
  let b := delivery P w lag
  let f := fun t => if r : ∃i,a i=t then b (Classical.choose r) else 0
  have unique (i j : Nat) (r : a i=a j) : i=j := by
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · have : a i<a j := TrackTriplet.growing _ _ _ lt
      omega
    · exact eq
    have : a j<a i := TrackTriplet.growing _ _ _ gt
    omega
  have act (i : Nat) : f (a i)=b i := by
    have r : ∃k,a k=a i := ⟨i,rfl⟩
    dsimp only [f]
    rw [dif_pos r,unique _ _ (Classical.choose_spec r)]
  refine ⟨f,?_,?_,?_⟩
  · rintro _ _ ⟨i,_,rfl⟩ ⟨j,_,rfl⟩ l
    rw [act i,act j]
    exact orderedDelivery h lag (TrackTriplet.reflects l)
  · rintro _ ⟨i,_,rfl⟩
    rw [act i]
    exact phase h lag i
  intro t
  constructor
  · rintro ⟨i,v,rfl⟩
    rw [read h] at v
    exact ⟨_,⟨i,v,rfl⟩,act i⟩
  rintro ⟨_,⟨i,v,rfl⟩,rfl⟩
  exact ⟨i,by rw [read h];exact v,(act i).symm⟩

theorem detect (h : Latch.Emitter P w H) (lag : Nat) :
    TrackChime.Trio.locked (received P w lag) ↔ H := by
  obtain ⟨_,r⟩ := matching h lag
  rw [TrackChime.Trio.transport r,TrackTriplet.raw]
  exact TrackTriplet.alignedLock h (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))

theorem script (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) (lag : Nat) :
    TrackChime.Trio.locked (received Latch.Script.P (Latch.Script.word q s) lag) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  detect (Latch.Script.correct q s) lag

end Rule30.TrackUniform
