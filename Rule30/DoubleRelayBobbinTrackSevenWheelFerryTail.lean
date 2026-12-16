import Rule30.DoubleRelayBobbinTrackSevenWheelFerryInstall
import Rule30.DoubleRelayBobbinTrackPostExterior

/-! Arbitrary entry to the seven-turn clock. Every subsequent input comes from the same physical column. A returning western half-line gives a finite description of the original row. -/
namespace Rule30.TrackChime.Seven.Wheel.Ferry
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Ready)
open HiddenTile.Fir (view)
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Latch
open DoubleRelay.Bobbin.Track.Latch.Duo
open ForwardLoom.B75
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1600000

open Trio (State)
open Beacon.Long (test count)

def Equipped (x : Row) (p : Program) (m : Nat) (v : State) :=
  Ready (run x (1048576*m)) (control p m) (Diagonal.encode v)

def track (x : Row) (p : Program) (m : Nat) (v : State) : Nat → State
  | 0 => v
  | n+1 => p.next (phase (m+n)) (track x p m v n) (Diagonal.data x (m+n))

namespace Equipped
variable {x : Row} {p : Program} {m : Nat} {v : State} (g : Equipped x p m v)
include g

theorem visit (n : Nat) : Equipped x p (m+n) (track x p m v n) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    unfold Equipped at *
    rw [←Nat.add_assoc,Nat.mul_succ,run_add,track,Diagonal.data,run_add]
    exact Diagonal.step (p:=policy p (phase (m+n))) (h:=0) (s:=track x p m v n)
      ⟨ih.base.trans (released (p:=p) (m+n)),ih.word⟩

theorem loaded (n : Nat) :
    Ready (run x (1048576*(m+n))) (tape p (m+n) (control p (m+n+1)))
      (Diagonal.encode (track x p m v n)) :=
  ⟨(g.visit n).base.trans (released (p:=p) (m+n)),(g.visit n).word⟩

theorem enable (n : Nat) :
    Diagonal.enable x (m+n)=decide (track x p m v n≠3) := by
  rw [Diagonal.enable,run_add]
  exact (Diagonal.report (g.loaded n)).2

theorem watch (dense : Bool) (n u : Nat) (l : u<1048576) :
    test count dense x (1048576*(m+n)+u) ↔ track x p m v n=3 ∧ u=15679 := by
  have b := ForwardLoom.B75.Diagonal.blank (g.loaded (n+1))
  rw [←Nat.add_assoc,Nat.mul_succ,run_add] at b
  rw [Beacon.Long.shift]
  exact ForwardLoom.B75.Diagonal.detector (g.loaded n) b _ l

theorem sensor (dense : Bool) (t : Nat) (a : 1048576*m≤t) :
    test count dense x t ↔ ∃n,t=1048576*(m+n)+15679 ∧ track x p m v n=3 := by
  constructor
  · intro f
    obtain ⟨e,u⟩ := (g.watch dense (t/1048576-m) (t%1048576) (by omega)).mp
      (by rwa [show 1048576*(m+(t/1048576-m))+t%1048576=t by omega])
    exact ⟨_,by omega,e⟩
  rintro ⟨n,rfl,f⟩
  exact (g.watch _ _ _ (by decide)).mpr ⟨f,rfl⟩

theorem exterior : Post.finite x (1048576*m+7340032) := by
  apply Post.returning (d:=0) (by decide) (by decide)
  intro j l
  have a := (g.visit 7).base j l
  rw [periodic,Nat.mul_add] at a
  rw [Int.ofNat_zero,Int.sub_zero]
  exact a.trans (g.base j l).symm

theorem alarm (dense : Bool) (h : v=3) (n : Nat) :
    test count dense x (1048576*(m+n)+15679) := by
  apply (g.watch dense n _ (by decide)).mpr
  refine ⟨?_,rfl⟩
  induction n with
  | zero => exact h
  | succ n ih => rw [track,ih,p.closed]

end Equipped

end Rule30.TrackChime.Seven.Wheel.Ferry
