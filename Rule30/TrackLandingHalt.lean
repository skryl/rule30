import Rule30.TrackLandingReturn

namespace Rule30.TrackLanding
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line cursor)
open Latch (table)
open TrackTriplet (init first moment arm samples stream rest arrival pulses)
open TrackChime (adjust)
open TrackOrigin (board literal)
open TrackUniform (row tick bit pin stepSize turn gate retry base)
open TrackChime.Beat (Routed)
set_option Elab.async false

variable {P w u v : Word} {i j k d m n : Nat} {b : Bool} {H : Prop}

/-- The map is an existential witness for a change of time coordinate
in the proof. It is never used by the relay or the receiver. -/
theorem matching (h : Latch.Emitter P w H) (pick : Nat → Slot) :
    ∃f,Routed (pulses P w (adjust w)) (high P w pick) f := by
  classical
  let a := arrival P w (adjust w)
  let b := fun i => target P w i (pick i)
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
    exact ordered h (TrackTriplet.reflects l) _ _
  · rintro _ ⟨i,_,rfl⟩
    rw [act i]
    exact phase h i _
  intro t
  constructor
  · rintro ⟨i,v,rfl⟩
    rw [physical h,TrackUniform.read h] at v
    exact ⟨_,⟨i,v,rfl⟩,act i⟩
  rintro ⟨_,⟨i,v,rfl⟩,rfl⟩
  exact ⟨i,by rw [physical h,TrackUniform.read h];exact v,(act i).symm⟩

theorem detect (h : Latch.Emitter P w H) (pick : Nat → Slot) :
    TrackChime.Trio.locked (high P w pick) ↔ H := by
  obtain ⟨_,r⟩ := matching h pick
  rw [TrackChime.Trio.transport r,TrackTriplet.raw]
  exact TrackTriplet.alignedLock h (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))

theorem halt (h : Latch.Emitter P w H) (x : Int) :
    TrackChime.Trio.locked (stations P w x) ↔ H := by
  obtain ⟨_,q⟩ := select P w x
  rw [q,detect h]

theorem script (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) (x : Int) :
    TrackChime.Trio.locked (stations Latch.Script.P (Latch.Script.word q s) x) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  halt (Latch.Script.correct q s) x

end Rule30.TrackLanding
