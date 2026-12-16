import Rule30.TrackTripletResult
import Rule30.TrackChimeTrioAlarm

namespace Rule30.TrackTriplet
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line cursor)
open ForwardLoom.Spur
open TrackClock
open Latch (table)
set_option Elab.async false

variable {P w u v : Word} {i j k d m n : Nat} {b : Bool} {H : Prop}

open TrackChime (adjust)
open TagRelay.Apex.Beacon.Long (test count)
open TrackChime.Trio (Armed date bit agrees trace)
set_option maxHeartbeats 900000

/-- A single alignment delay, computed at startup. -/
def pause (w : Word) (k : Nat) := 2097152*((8*adjust w)%35+35*k)

theorem grid (P w : Word) (k i : Nat) :
    ∃n,date 0 n=arrival P w (pause w k) i := by
  have m : (panel (table P)).P%2097152=0 := by
    rw [ticks P,show 192*P.length+284=21+(192*P.length+263) by omega,Nat.pow_add,
      show 2^21=2097152 from rfl]
    omega
  have a : (panel (table P)).P*moment P w i%2097152=0 := by
    rw [Nat.mul_mod,m,Nat.zero_mul]
  refine ⟨arrival P w (pause w k) i/2097152,?_⟩
  unfold TrackChime.Trio.date arrival pause
  rw [physical]
  omega

theorem alignedPause (w : Word) (k : Nat) : pause w k%35=adjust w := by
  have : adjust w<35 := Nat.mod_lt _ (by decide)
  unfold pause
  omega

theorem raw (f : Nat → Prop) : TrackChime.Trio.locked f ↔ locked f := by
  simp only [TrackChime.Trio.locked,locked,close,lock,and_assoc]

theorem streamEq (P w : Word) (k : Nat) {z : Nat → Bool}
    (a : ∀n,z n=true ↔ pulses P w (pause w k) (date 0 n)) :
    trace z 0=pulses P w (pause w k) := by
  funext t
  apply propext
  constructor
  · rintro ⟨n,u,rfl⟩
    exact (a n).mp u
  rintro ⟨i,v,rfl⟩
  obtain ⟨n,g⟩ := grid P w k i
  exact ⟨n,(a n).mpr ⟨i,v,g.symm⟩,g⟩

/-- Physical sender obligation. A request is a local zero at site 160.
No external phase, counter or halt predicate occurs here. -/
def supplies (P w : Word) (x : Row) (k : Nat) :=
  ∀i j,j<2 → TrackChime.Gate.asked x (2*i+j) →
    (bit x (2*i+j)=true ↔ pulses P w (pause w k) (date 0 i))

theorem supplied {x : Row} (g : Armed x 0) (e : supplies P w x k) :
    ∃z,agrees x 0 z ∧ trace z 0=pulses P w (pause w k) := by
  classical
  let z (i : Nat) := decide (pulses P w (pause w k) (date 0 i))
  have h : TrackChime.Trio.repeated x z := by
    intro i j l r
    exact Bool.eq_iff_iff.mpr ((e i j l r).trans decide_eq_true_iff.symm)
  exact ⟨z,TrackChime.Trio.enough g h,streamEq P w k (fun _=>decide_eq_true_iff)⟩

theorem conditional (h : Latch.Emitter P w H) {x : Row} (g : Armed x 0)
    (e : supplies P w x k) (dense : Bool) :
    ((∃t,test count dense x t) ↔ H) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15163)) ↔ H) := by
  obtain ⟨z,a,r⟩ := supplied g e
  rw [TrackChime.Trio.alarm g a,TrackChime.Trio.forever g a,r,raw,
    alignedLock h (alignedPause w k)]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem physicalAlarm (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    {x : Row} (g : Armed x 0) (e : supplies Latch.Script.P (Latch.Script.word q s) x k)
    (dense : Bool) :
    (∃t,test count dense x t) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (conditional (Latch.Script.correct q s) g e dense).1

end Rule30.TrackTriplet
