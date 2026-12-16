import Rule30.TrackUniformTransport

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

open TrackChime.Trio (Armed agrees trace)
open TagRelay.Apex.Beacon.Long (test count)

/-- Requested values for an autonomous connection. The same three
sites, timing and receiver apply to all tape lengths. This states the
obligation on a sender. It does not implement one. -/
def supplies (P w : Word) (x : Row) (lag : Nat) :=
  ∀i j,j<2 → TrackChime.Gate.asked x (2*i+j) →
    (TrackChime.Trio.bit x (2*i+j)=true ↔
      received P w lag (TrackChime.Trio.date 0 i))

theorem supplied (h : Latch.Emitter P w H) {x : Row} (g : Armed x 0)
    (e : supplies P w x k) :
    ∃z,agrees x 0 z ∧ trace z 0=received P w k := by
  classical
  let z (i : Nat) := decide (received P w k (TrackChime.Trio.date 0 i))
  have a : TrackChime.Trio.repeated x z := by
    intro i j l r
    exact Bool.eq_iff_iff.mpr ((e i j l r).trans decide_eq_true_iff.symm)
  refine ⟨z,TrackChime.Trio.enough g a,?_⟩
  funext t
  apply propext
  constructor
  · rintro ⟨i,v,rfl⟩
    exact of_decide_eq_true v
  rintro ⟨i,v,rfl⟩
  obtain ⟨n,p⟩ := slots h k i
  exact ⟨n,decide_eq_true ⟨i,v,p.symm⟩,p⟩

theorem conditional (h : Latch.Emitter P w H) {x : Row} (g : Armed x 0)
    (e : supplies P w x k) (dense : Bool) :
    ((∃t,test count dense x t) ↔ H) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15163)) ↔ H) := by
  obtain ⟨_,a,r⟩ := supplied h g e
  rw [TrackChime.Trio.alarm g a,TrackChime.Trio.forever g a,r,detect h]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem scriptAlarm (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    {x : Row} (g : Armed x 0) (e : supplies Latch.Script.P (Latch.Script.word q s) x k)
    (dense : Bool) :
    (∃t,test count dense x t) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (conditional (Latch.Script.correct q s) g e dense).1

end Rule30.TrackUniform
