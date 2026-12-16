import Rule30.DoubleRelayBobbinTrackSevenSpareLoss
import Rule30.DoubleRelayBobbinTrackSevenWheelScript

/-! The same physical register on both eight-rule clocks. A missing
high may occur before or after the signal reaches its terminal cycle. -/
namespace Rule30.TrackChime.Seven.Spare
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open ForwardLoom.B75.Diagonal (data enable agrees)
open Wheel (Phase phase date)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 2000000
open DoubleRelay.Bobbin.Track.Latch
open HiddenTile.Ivy.Fifo (Word)
open Wheel (Link pitch Slots Supplies sent highs)

variable {p v : Word} {H : Prop} {lit : Bool} {x : Row}
    {u y : Nat → Prop} {f : Nat → Nat} {start loss : Nat}

theorem often (t : Duo.Tuned p) (h : Emitter p v H) (safe : ¬H → Edge.Last p v)
    (lit : Bool) (halt : H) : Often (Duo.left lit) (Duo.right lit) (Duo.pulses p v lit 0) := by
  intro n
  obtain ⟨i,j,l,e,a,b⟩ := (Duo.persists t h safe lit 0 n).mpr halt
  cases lit <;> exact ⟨_,_,l,e,a,b⟩

def receiver (lit : Bool) := pair (Duo.left lit) (Duo.right lit)

theorem direct (t : Duo.Tuned p) (h : Emitter p v H) (safe : ¬H → Edge.Last p v)
    (z : Once (Duo.pulses p v lit 0) u start loss) (g : Armed (receiver lit) x)
    (l : Link u f) (e : Wheel.Supplies x (sent u f)) (dense : Bool) :
    ((∃j,test count dense x j) ↔ H) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔ H) :=
  robust (by cases lit <;> decide) (Wheel.criterion t h safe lit).mp
    (often t h safe lit) z g l e dense

theorem Once.retime (z : Once u y start loss) (lit : Bool) :
    Once (sent u (pitch lit)) (sent y (pitch lit)) (pitch lit start) (pitch lit loss) := by
  have mono {a b : Nat} (h : a≤b) : pitch lit a≤pitch lit b := by
    apply Nat.le_of_not_lt
    intro w
    exact Nat.not_lt_of_ge h ((Wheel.pitchOrder _).mp w)
  constructor
  · rintro _ ⟨i,e,rfl⟩
    have b := z.genuine i e
    exact ⟨mono b.1,i,b.2,rfl⟩
  rintro _ l e ⟨i,b,rfl⟩
  have m : start≤i := Nat.le_of_not_lt (fun h =>
    Nat.not_lt_of_ge l ((Wheel.pitchOrder _).mpr h))
  exact ⟨i,z.service _ m (fun r => e (congrArg _ r)) b,rfl⟩

theorem Often.retime (z : Often (Duo.left lit) (Duo.right lit) u) :
    Often 0 4 (sent u (pitch lit)) := by
  intro n
  obtain ⟨i,j,l,r,a,b⟩ := z n
  have t : n≤pitch lit i := by unfold Wheel.pitch;split <;> omega
  exact ⟨_,_,t,(Wheel.pitchEdge r.1 r.2.2.1).mpr r,(Wheel.pitchPhase _ _).1.mpr a,
    (Wheel.pitchPhase _ _).2.mpr b⟩

theorem shared (t : Duo.Tuned p) (h : Emitter p v H) (safe : ¬H → Edge.Last p v)
    (z : Once (Duo.pulses p v lit 0) u start loss)
    (g : Armed (pair 0 4) x) (e : Wheel.Supplies x (sent u (pitch lit))) (dense : Bool) :
    ((∃j,test count dense x j) ↔ H) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔ H) := by
  have grid : Slots u lit := fun i b => Wheel.aligned t h lit i (z.genuine i b).2
  obtain ⟨w,c,r⟩ := Wheel.receive (Wheel.pitchSlots grid) e
  rw [detected g c,repeats g c,recognized (by decide : (0:Nat)≠4),r,
    (z.retime lit).valid ((Wheel.transformed _ _).trans (Wheel.criterion t h safe lit)).mp
      (fun y => (often t h safe lit y).retime)]
  exact ⟨Iff.rfl,Iff.rfl⟩

variable {n : Nat} (m : Fin n → Two.Instr (Fin n)) (c : Two.Config (Fin n))

theorem script (z : Once (highs m c lit) u start loss) (g : Armed (receiver lit) x)
    (l : ∀i j,u i → u j → i<j → f i≤f j)
    (e : Wheel.Supplies x (sent u (Wheel.courier lit f))) (dense : Bool) :
    ((∃j,test count dense x j) ↔ Halts (Two.step m) (Two.stopped m) c) ∧
    ((∃j,∀k,j≤k → test count dense x (1048576*k+15679)) ↔
      Halts (Two.step m) (Two.stopped m) c) :=
  direct Edge.Script.tuned (Edge.Script.correct m c) (Edge.Script.last m c) z g
    (Wheel.through (fun i b => Wheel.aligned Edge.Script.tuned (Edge.Script.correct m c)
      lit i (z.genuine i b).2) l) e dense

theorem universal (z : Once (highs m c lit) u start loss) (g : Armed (pair 0 4) x)
    (e : Wheel.Supplies x (sent u (pitch lit))) (dense : Bool) :
    ((∃j,test count dense x j) ↔ Halts (Two.step m) (Two.stopped m) c) ∧
    ((∃j,∀k,j≤k → test count dense x (1048576*k+15679)) ↔
      Halts (Two.step m) (Two.stopped m) c) :=
  shared Edge.Script.tuned (Edge.Script.correct m c) (Edge.Script.last m c) z g e dense

end Rule30.TrackChime.Seven.Spare
