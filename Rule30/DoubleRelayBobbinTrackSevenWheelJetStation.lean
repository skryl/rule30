import Rule30.DoubleRelayBobbinTrackSevenWheelJetPlan

/-! The fixed detector test on the continuing receiver, with a one-bit comparison at the first eligible match. -/
namespace Rule30.TrackChime.Seven.Wheel.Jet
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Ready)
open HiddenTile.Fir (view)
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Latch
open DoubleRelay.Bobbin.Track.Latch.Duo
open ForwardLoom.B75
open Sprint (D Q hops)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2200000

open Beacon.Long (test count)
namespace Plan
variable (s : Plan) (x : Row) (p : Program) (a : Harbor.Lane)

theorem column :
    Diagonal.data (s.install x p a) s.m=s.bit x ∧
    Diagonal.enable (s.install x p a) s.m=true := by
  have f := s.delivered x p a
  have c := s.elapsed
  rw [Diagonal.data,Diagonal.enable,
    show 1048576*s.m+13577=s.time+(flight s.d+662) by omega,
    show 1048576*s.m+13578=s.time+(flight s.d+663) by omega]
  constructor
  · rw [run_add];exact f.data
  rw [run_add];exact f.enable

def result := p.next (phase s.m) (Harbor.state a) (s.bit x)

theorem enter : Ferry.Equipped (s.install x p a) p (s.m+1) (s.result x p a) := by
  have f := (s.delivered x p a).ready
  have c := s.elapsed
  rw [←run_add,show s.time+(flight s.d+1035661)=1048576*(s.m+1) by omega] at f
  exact f

theorem finite : Post.finite (s.install x p a) (1048576*(s.m+1)+7340032) :=
  (s.enter x p a).exterior

theorem first (dense : Bool) :
    test count dense (s.install x p a) (1048576*(s.m+1)+15679) ↔ s.result x p a=3 := by
  rw [(s.enter x p a).watch dense 0 15679 (by decide)]
  exact and_iff_left rfl

theorem confirm (dense : Bool) :
    test count dense (s.install x (receiver true) 1) (1048576*(s.m+1)+15679) ↔
      s.bit x=true ∧ s.time%7=0 := by
  rw [s.first _ _ _ dense,←s.phase_eq]
  change (pair 4 0).next _ 1 (s.bit x)=3 ↔ _
  cases e : s.bit x <;> simp [pair]
  split <;> simp_all

theorem forever (dense : Bool) (b : s.bit x=true) (r : s.time%7=0) (n : Nat) :
    test count dense (s.install x (receiver true) 1) (1048576*(s.m+1+n)+15679) :=
  (s.enter _ _ _).alarm dense ((s.first _ _ _ dense).mp
    ((s.confirm _ dense).mpr ⟨b,r⟩)) n

end Plan

end Rule30.TrackChime.Seven.Wheel.Jet
