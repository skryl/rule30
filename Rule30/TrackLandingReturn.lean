import Rule30.TrackLandingOrder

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

/-- The receiver is offset by 164 sites from the coordinates used
for the source. Every local hop takes one complete 35-block turn. -/
def target (P w : Word) (i : Nat) (s : Slot) :=
  date P w i s + (turn-1) + turn*(site P w i s).toNat

def high (P w : Word) (choice : Nat → Slot) (t : Nat) :=
  ∃i,run (row P w) (date P w i (choice i)) (site P w i (choice i))=true ∧
    target P w i (choice i)=t

/-- Take every visit in just one spatial residue class. -/
def stations (P w : Word) (x : Int) (t : Nat) :=
  ∃i s,site P w i s%143=x%143 ∧
    run (row P w) (date P w i s) (site P w i s)=true ∧ target P w i s=t

theorem select (P w : Word) (x : Int) :
    ∃f,stations P w x=high P w f := by
  let f := fun i => Classical.choose (unique P w i x)
  have z (i : Nat) (s : Slot) : site P w i s%143=x%143 ↔ s=f i :=
    Classical.choose_spec (unique P w i x) s
  refine ⟨f,?_⟩
  funext t
  apply propext
  constructor
  · rintro ⟨i,s,l,u,r⟩
    rw [(z i s).mp l] at u r
    exact ⟨i,u,r⟩
  rintro ⟨i,u,r⟩
  exact ⟨i,_,(z i _).mpr rfl,u,r⟩

theorem ordered (h : Latch.Emitter P w H) (a : i<j) (r s : Slot) :
    target P w i r<target P w j s := by
  obtain ⟨l,v⟩ := moving h a r s
  unfold target turn
  omega

theorem phase (h : Latch.Emitter P w H) (i : Nat) (s : Slot) :
    target P w i s%35=arrival P w (adjust w) i%35 := by
  rw [←TrackUniform.phase h 0 i]
  have := (repeats P w i s).1
  unfold target date TrackUniform.delivery turn
  omega

theorem grid (h : Latch.Emitter P w H) (i : Nat) (s : Slot) :
    target P w i s%2097152=0 := by
  obtain ⟨n,e⟩ := TrackUniform.slots h 0 i
  have := (repeats P w i s).2
  unfold TrackChime.Trio.date TrackUniform.delivery turn at e
  unfold target date turn
  omega

end Rule30.TrackLanding
