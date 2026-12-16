import Rule30.ForwardLoomB75DiagonalAlarm
import Rule30.TrackTripletSupply

namespace Rule30.ForwardLoom.B75.Diagonal
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Rule30.Ruler (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has agree evolve)
open Rule30.Plan.Packed (join)
set_option Elab.async false
set_option maxHeartbeats 2000000

/-! The moving source still needs a physical channel. It must reproduce
its pulse dates at the stationary column up to latching. -/

open DoubleRelay.Bobbin.Track DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Beacon.Long (test count)
open Rule30.TrackTriplet (arrival pulses pause)

variable {P w : Word} {u : Nat → Bool} {x : Row} {k n : Nat} {H : Prop}

theorem grid (P w : Word) (k i : Nat) :
    ∃m,date 0 m=arrival P w (pause w k) i := by
  obtain ⟨j,h⟩ := TrackTriplet.grid P w k i
  refine ⟨2*j,?_⟩
  unfold TrackChime.Trio.date at h
  unfold date
  omega

theorem streamEq (P w : Word) (k : Nat)
    (a : ∀n,u n=true ↔ pulses P w (pause w k) (date 0 n)) :
    trace u 0=pulses P w (pause w k) := by
  funext t
  apply propext
  constructor
  · rintro ⟨n,v,rfl⟩
    exact (a n).mp v
  rintro ⟨i,v,rfl⟩
  obtain ⟨n,g⟩ := grid P w k i
  exact ⟨n,(a n).mpr ⟨i,v,g.symm⟩,g⟩

def supplies (P w : Word) (x : Row) (k : Nat) :=
  ∀n,enable x n=true → (data x n=true ↔ pulses P w (pause w k) (date 0 n))

theorem supplied (e : supplies P w x k) :
    ∃u,agrees x u ∧ trace u 0=pulses P w (pause w k) := by
  classical
  let u (n : Nat) := decide (pulses P w (pause w k) (date 0 n))
  refine ⟨u,?_,streamEq P w k (fun _ => decide_eq_true_iff)⟩
  intro n h
  exact Bool.eq_iff_iff.mpr ((e n h).trans decide_eq_true_iff.symm)

theorem conditional (h : Latch.Emitter P w H) (g : Armed standard x 0)
    (e : supplies P w x k) (dense : Bool) :
    ((∃t,test count dense x t) ↔ H) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔ H) := by
  obtain ⟨u,a,r⟩ := supplied e
  rw [alarm g a,forever g a,r,TrackTriplet.raw,TrackTriplet.alignedLock h
    (TrackTriplet.alignedPause w k)]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem physicalAlarm (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    (g : Armed standard x 0) (e : supplies Latch.Script.P (Latch.Script.word q s) x k)
    (dense : Bool) :
    (∃t,test count dense x t) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (conditional (Latch.Script.correct q s) g e dense).1

end Rule30.ForwardLoom.B75.Diagonal
