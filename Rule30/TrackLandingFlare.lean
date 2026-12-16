import Rule30.TrackLandingBeam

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

def contacts (P w : Word) (x : Int) (t : Nat) :=
  ∃i s,flare P w i s=x%143 ∧
    run (row P w) (date P w i s) (site P w i s)=true ∧ target P w i s=t

/-- The Flare clock can select its own phase at every command.
This only certifies phase and the exposed cells on the right.
It makes no assertion about the required half-line on the left. -/
theorem ready (h : Latch.Emitter P w H) (i : Nat) (x : Int) :
    ∃s : Slot,flare P w i s=x%143 ∧
      Quiet.Beam (row P w) (date P w i s) (site P w i s) (stream P w i) (3*i+3) ∧
      target P w i s%2097152=0 ∧
      target P w i s%35=arrival P w (adjust w) i%35 := by
  obtain ⟨s,u⟩ := allPhases P w i x
  have c := corridor h i s
  rw [TrackUniform.read h,TrackTriplet.valid h] at c
  exact ⟨s,(u s).mpr rfl,c,grid h i s,phase h i s⟩

theorem choose (P w : Word) (x : Int) :
    ∃f,contacts P w x=high P w f := by
  let f := fun i => Classical.choose (allPhases P w i x)
  have z (i : Nat) (s : Slot) : flare P w i s=x%143 ↔ s=f i :=
    Classical.choose_spec (allPhases P w i x) s
  refine ⟨f,?_⟩
  funext t
  apply propext
  constructor
  · rintro ⟨i,s,l,u,r⟩
    rw [(z i s).mp l] at u r
    exact ⟨i,u,r⟩
  rintro ⟨i,u,r⟩
  exact ⟨i,_,(z i _).mpr rfl,u,r⟩

theorem aligned (h : Latch.Emitter P w H) (x : Int) :
    TrackChime.Trio.locked (contacts P w x) ↔ H := by
  obtain ⟨_,q⟩ := choose P w x
  rw [q,detect h]

theorem fixed (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) (x : Int) :
    TrackChime.Trio.locked (contacts Latch.Script.P (Latch.Script.word q s) x) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  aligned (Latch.Script.correct q s) x

end Rule30.TrackLanding
