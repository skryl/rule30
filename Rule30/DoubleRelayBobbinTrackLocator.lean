import Rule30.DoubleRelayBobbinTrackLocatorArm
import Rule30.DoubleRelayBobbinTrackLocatorLate

/-! A fixed column with intrinsic arming exactly recognizes every moving report on a fixed eight-rule interpreter. Two adjacent columns suffice instead for eventual recognition from every recording start. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Locator
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
open Origin (core place Stream record back)
set_option Elab.async false

namespace Fixed
open Queue.Diagonal (column)
open Latch.Script (program board)
variable {n : Nat} (q : Bobbin.Script.Table n) (c : Bobbin.Script.State n)
local notation "W" => Latch.Script.tape q c
local notation "T" => Queue.stamp program W

def raw := Probe.seed program W

/-- A sparse single-column decoder on the usual prepared board. -/
theorem every (t : Nat) :
    Probe.ring program 0 (column (board q c)) t=true ↔
    ∃i,Contact.sensor (Queue.data program).length (board q c) i t := by
  have h := Probe.precise (t:=t) (P:=Latch.Script.P) (v:=Latch.Script.word q c)
    (Probe.long _ _ _) (g:=0) (Nat.zero_le _)
  have d : Probe.field program 0 W=board q c := by
    funext i
    simp [Probe.field,place,Latch.Script.board,Latch.Script.encoding]
  change Probe.field (Latch.table Latch.Script.P) 0 (Weave.input (Latch.Script.word q c))=_
    at d
  rw [d] at h
  exact h

/-- The recording can also start anywhere during preparation. The
raw row is the finite master seed with a single input-dependent shift.
The same stationary column arms itself and checks the tape. -/
theorem intrinsic {s : Nat} (e : s≤T) (B : Nat) :
    Probe.hear program (column (run (raw q c) s)) B=true ↔
    T≤s+B ∧ ∃i,Contact.sensor (Queue.data program).length (board q c) i (s+B-T) := by
  rw [raw,Probe.release e]
  exact and_congr_right' (Probe.precise (P:=Latch.Script.P) (v:=Latch.Script.word q c)
    (Probe.long _ _ _) (Probe.east_le _))

theorem accepted {s : Nat} (e : s≤T) :
    (∃B,Probe.hear program (column (run (raw q c) s)) B=true) ↔
      Halts (Two.step q) (Two.stopped q) c := by
  constructor
  · rintro ⟨B,l⟩
    obtain ⟨_,i,f⟩ := (intrinsic q c e B).mp l
    exact (Latch.Script.moving q c).mp ⟨i,_,f⟩
  intro h
  obtain ⟨i,t,l⟩ := (Latch.Script.moving q c).mpr h
  refine ⟨T-s+t,(intrinsic q c e _).mpr ⟨by omega,i,?_⟩⟩
  rwa [show s+(T-s+t)-T=t by omega]

theorem unbounded {s : Nat} (e : s≤T) :
    (∀k,∃B,k≤B ∧ Probe.hear program (column (run (raw q c) s)) B=true) ↔
      Halts (Two.step q) (Two.stopped q) c := by
  constructor
  · intro h
    obtain ⟨B,_,l⟩ := h 0
    exact (accepted q c e).mp ⟨B,l⟩
  intro h k
  obtain ⟨i,t,u,v,l⟩ := ((Latch.Script.correct q c).repeated k).mpr h
  refine ⟨T-s+t,by omega,(intrinsic q c e _).mpr ⟨by omega,i,?_⟩⟩
  rwa [show s+(T-s+t)-T=t by omega]

end Fixed

end Rule30.DoubleRelay.Bobbin.Track.Locator
