import Rule30.TrackLandingFlare
import Rule30.ForwardLoomB75DiagonalTrack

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

open ForwardLoom.B75
open TagRelay.Apex.Beacon.Long (test count)
variable {x : Row} {z : Int}

/-- A condition on the unedited detector input. Every open slot must
agree with the delivered signal, including the quiet slots. -/
def supplies (P w : Word) (x : Row) (z : Int) :=
  ∀n,Diagonal.enable x n=true →
    (Diagonal.data x n=true ↔ contacts P w z (Diagonal.date 0 n))

theorem supplied (h : Latch.Emitter P w H) (e : supplies P w x z) :
    ∃u,Diagonal.agrees x u ∧ Diagonal.trace u 0=contacts P w z := by
  classical
  let u (n : Nat) := decide (contacts P w z (Diagonal.date 0 n))
  refine ⟨u,fun n l => Bool.eq_iff_iff.mpr ((e n l).trans decide_eq_true_iff.symm),?_⟩
  funext t
  apply propext
  constructor
  · rintro ⟨n,a,rfl⟩
    exact of_decide_eq_true a
  rintro ⟨i,s,p,v,rfl⟩
  have l := grid h i s
  have f : Diagonal.date 0 (target P w i s/1048576)=target P w i s := by
    unfold Diagonal.date
    omega
  exact ⟨_,decide_eq_true ⟨i,s,p,v,f.symm⟩,f⟩

theorem conditional (h : Latch.Emitter P w H) (g : Diagonal.Armed Diagonal.standard x 0)
    (e : supplies P w x z) (dense : Bool) :
    ((∃t,test count dense x t) ↔ H) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔ H) := by
  obtain ⟨u,a,r⟩ := supplied h e
  rw [Diagonal.alarm g a,Diagonal.forever g a,r,aligned h]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Rule30.TrackLanding
