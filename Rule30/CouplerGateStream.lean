import Rule30.CouplerGateFixed
import Rule30.CouplerGateRegister

/-! A single fixed finite register, updated on every observed
launch with no boundary metadata. Queue.Event and Sample are
moving observations. The external launch clock is unbounded. -/
namespace Rule30.Coupler.Gate
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine letter middle record clock)
open Track (machine)
open Return (table prog begin atStep)
set_option maxHeartbeats 450000
set_option maxRecDepth 7400
set_option Elab.async false
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (live)
variable {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
variable {P u : Word} {w : List α} {s : Nat → Bool}
open Queue (board panel Panel Event ticks data)
open Queue.Flare.Focus.Path (state)
open Weave.QueueRun (seed)

def Reports (d g : Nat) (x : Row) :=
  ∃ t s y,Trace d x s t y ∧ ready g (register g s t)=true

theorem stream (d g : Nat) (l : 1≤g) (x : Row) :
    Reports d g x ↔ test d g x := by
  constructor
  · rintro ⟨t,h,y,f,e⟩
    obtain ⟨i,rfl,q⟩ := (accepts _ l _ _).mp e
    rw [show 8*i+13+g=8*i+12+g+1 by omega] at f
    exact ⟨_,_,_,f,q⟩
  rintro ⟨i,h,y,f,e⟩
  exact ⟨_,_,_,f,(accepts _ l _ _).mpr ⟨i,by omega,e⟩⟩

open Weave.Counter (Program)
variable {m : Nat} (p : Program (Fin m)) (z : Two.Config (Fin m))

theorem streamFixed :
    Reports (width Track.Twin.Fixed.P) 16777241 (Track.Twin.Fixed.row p z) ↔
      Halts (Two.step p) (Two.stopped p) z :=
  (stream _ _ (by decide) _).trans (fixed p z)

private theorem packet {d g : Nat} {x : Row} {P u : Word} (t : 1≤g)
    (w : ∃i y, let j := 8*i+12+g
                 let h := rawHeads P u
                 Trace d x h (j+1) y ∧ window g h (8*i)=true ∧ Beacon.Fires P u j false ∧
                 ∀n,Beacon.watch P u j n x=true) :
    ∃j y, let h := rawHeads P u
          Trace d x h (j+1) y ∧ ready g (register g h (j+1))=true ∧
          Beacon.Fires P u j false ∧ ∀n,Beacon.watch P u j n x=true := by
  obtain ⟨i,y,h,m,l,e⟩ := w
  exact ⟨_,y,h,(accepts _ t _ _).mpr ⟨i,by omega,m⟩,l,e⟩

theorem online (d : Halts (Two.step p) (Two.stopped p) z) :
    ∃ j y, let h := rawHeads Track.Twin.Fixed.P (Beacon.raw p z)
           Trace (width Track.Twin.Fixed.P) (Track.Twin.Fixed.row p z) h (j+1) y ∧
           ready 16777241 (register 16777241 h (j+1))=true ∧
           Beacon.Fires Track.Twin.Fixed.P (Beacon.raw p z) j false ∧
           ∀n,Beacon.watch Track.Twin.Fixed.P (Beacon.raw p z) j n (Track.Twin.Fixed.row p z)=true := by
  exact packet (by decide) (witness p z d)

end Rule30.Coupler.Gate
