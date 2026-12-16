import Rule30.DoubleRelayBobbinTrackAlignRoute
import Rule30.DoubleRelayBobbinTrackLatchFixed

/-! A single fixed receiver, with one fixed delay for all source rows.
The theorem explicitly assumes delivery to the requested contact cells.
It does not join the source and receiver into an unassisted circuit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Align
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Spur
open Rotor.Front.Pair.Compass
open Queue (panel data launch)
open TrackOrigin (board)
open TrackTriplet (init moment samples)
open Latch (table)
open Ruler (frame)
set_option Elab.async false

variable {p : CTS.Program} {P u v w : Word} {H : Prop} {a b c i j k n : Nat}

open TagRelay.Apex.Beacon.Long (test count)
open TrackChime.Trio (Armed bit agrees trace)
set_option maxHeartbeats 900000

def Supplies (P w : Word) (x : Row) (f : Nat → Nat) :=
  ∀i j,j<2 → TrackChime.Gate.asked x (2*i+j) →
    (TrackChime.Trio.bit x (2*i+j)=true ↔
      Marked (contact P w) f (TrackChime.Trio.date 0 i))

variable {x : Row} {f : Nat → Nat}

theorem convert (z : Route P w f) (g : Armed x 0) (e : Supplies P w x f) :
    ∃u,TrackChime.Trio.agrees x 0 u ∧ TrackChime.Trio.trace u 0=Marked (contact P w) f := by
  classical
  let u (i : Nat) := decide (Marked (contact P w) f (TrackChime.Trio.date 0 i))
  have h : TrackChime.Trio.repeated x u := by
    intro i j l r
    exact Bool.eq_iff_iff.mpr ((e i j l r).trans decide_eq_true_iff.symm)
  refine ⟨u,TrackChime.Trio.enough g h,?_⟩
  funext t
  apply propext
  constructor
  · rintro ⟨n,p,rfl⟩
    exact of_decide_eq_true p
  rintro ⟨i,b,rfl⟩
  have d := z.grid i b
  unfold block at d
  have k : TrackChime.Trio.date 0 (f i/2097152)=f i := by unfold TrackChime.Trio.date;omega
  exact ⟨_,decide_eq_true ⟨i,b,k.symm⟩,k⟩

theorem conditional (h : Latch.Emitter P w H) (z : Route P w f)
    (g : Armed x 0) (e : Supplies P w x f) (dense : Bool) :
    ((∃t,test TagRelay.Apex.Beacon.Long.count dense x t) ↔ H) ∧
    ((∃j,∀m,j≤m → test TagRelay.Apex.Beacon.Long.count dense x (1048576*m+15163)) ↔ H) := by
  obtain ⟨u,q,l⟩ := convert z g e
  rw [TrackChime.Trio.alarm g q,TrackChime.Trio.forever g q,l,TrackTriplet.raw,routed h z]
  exact ⟨Iff.rfl,Iff.rfl⟩

def Wait (P w : Word) (k : Nat → Nat) (i : Nat) :=
  receipt P w i+span*k i

theorem later (h : Latch.Emitter P w H) (k : Nat → Nat)
    (d : Ordered (contact P w) (Wait P w k)) : Route P w (Wait P w k) := by
  refine ⟨d,?_,?_⟩
  · intro i _
    have t := aligned h i
    unfold Wait span block at *
    rw [Nat.mul_assoc]
    omega
  intro i _
  rw [Wait,span,Nat.mul_assoc,Nat.add_mul_mod_self_left]

variable (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem fixed (g : Armed x 0) (e : Supplies Latch.Fixed.P (Latch.Fixed.word q s) x
    (receipt Latch.Fixed.P (Latch.Fixed.word q s))) (dense : Bool) :
    (∃t,test TagRelay.Apex.Beacon.Long.count dense x t) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (conditional (Latch.Fixed.correct q s) (standard (Latch.Fixed.correct q s)) g e dense).1

theorem script (g : Armed x 0) (e : Supplies Latch.Script.P (Latch.Script.word q s) x
    (receipt Latch.Script.P (Latch.Script.word q s))) (dense : Bool) :
    (∃t,test TagRelay.Apex.Beacon.Long.count dense x t) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (conditional (Latch.Script.correct q s) (standard (Latch.Script.correct q s)) g e dense).1

end Rule30.DoubleRelay.Bobbin.Track.Align
