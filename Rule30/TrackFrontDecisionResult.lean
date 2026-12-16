import Rule30.TrackFrontDecisionBudget
import Rule30.QueueVetoFuseTrackVelocityPatch

namespace Rule30.TrackFront.Decision
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseTrack.Splice (pack cover drive)
open Center.Reverse (word short)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 480000

/-! A finite patch with a periodic eastern tail reaches a contact
in bounded time. The Wicket branch can still wait without a deadline. -/

open QueueVeto.FuseTrack.Velocity (Bound Eastern delay clockBound limit)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Coupler.Wicket (Ready Low fire)

variable {x : Row} {q a m d i : Int} {P T : Nat}

theorem reach (h : Spot x q a) (g : Bound x m) :
    Reached x q (delay m a+17801) := by
  let r := delay m a+1
  obtain ⟨b,f,_⟩ := walk h r
  obtain ⟨c,u,w⟩ := g.future h (by unfold r;omega) f 17800
  rw [run_add,show q+39*↑(r+17800:Nat)=q+39*↑r+39*17800 by omega] at u
  obtain ⟨t,l,y,z,v⟩ := budget f u w
  refine ⟨r+t,by unfold r;omega,y,?_⟩
  rw [run_add,show q+39*↑(r+t:Nat)=q+39*↑r+39*↑t by omega]
  exact ⟨z,v⟩

def Classified (x : Row) (q i : Int) (n : Nat) :=
  ∃t : Nat,t≤n ∧ ∃b : Int,
    (Spot (run x t) (q+39*↑t) b ∧ 16≤mark (run x t) (q+39*↑t) b ∧ Reports x i) ∨
    (Seal (run x t) b ∧ ¬Reports x i) ∨
    (Ready (run x t) b ∧ (Reports x i ↔ ∃k,Low (run x t) b k))

theorem classify (h : Spot x q a) (s : i+14≤a) (g : Bound x m) :
    Classified x q i (delay m a+17812) := by
  obtain ⟨t,l,b,u,v⟩ := reach h g
  rcases v with f|f|f
  · exact ⟨t,by omega,b,.inl ⟨u,f,(receiver h s).mpr ⟨t,b,u,f⟩⟩⟩
  · exact ⟨t,by omega,b,.inr (.inl ⟨f,fun w =>
      f.silent (i:=b-14) (by omega) ((later h s u).mp w)⟩)⟩
  have d : Reports x i ↔ fire (run x t) b ∨ ∃k,Low (run (run x t) 11) b k :=
    (later h s u).trans (gateAlarm f (by omega))
  by_cases e : fire (run x t) b
  · have a₁ := QueueVeto.FuseTrack.Phase.agree u.1 f.1
    obtain ⟨k,y⟩ := Coupler.Wicket.commit f e (q:=q+39*↑(t+1:Nat)) (by omega)
    refine ⟨t+1,by omega,b+2,.inl ⟨k,?_,d.mpr (.inl e)⟩⟩
    rw [run,y];decide
  refine ⟨t+11,by omega,b,.inr (.inr ?_)⟩
  rw [run_add]
  rw [or_iff_right e] at d
  exact ⟨Coupler.Wicket.cycle f e,d⟩

theorem periodic (h : Spot x q a) (s : i+14≤a) (g : Eastern x d P) :
    Classified x q i (delay (d+↑P+142) a+17812) :=
  classify h s g.bound

theorem moving (c : Clock) (h : Spot c.x q a) (s : i+14≤a) :
    Classified c.x q i (delay (limit c) a+17812) :=
  classify h s (clockBound c)

end Rule30.TrackFront.Decision
