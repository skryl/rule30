import Rule30.WatchHeadRearmTrial

/-! The common fifty-round insert distinguishes the first generated
mark on the entire domain of tapes of length at most one. The
always-active version supplies a counterexample to dropping cutoff. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Rearm.Trial
open Pulse (Word)

def fuel (w : Word) := packed (charge w)
def guard := some 50

theorem armed (d : Option Nat) (w : Word) : Armed (start d w) (mode d) :=
  installed _ _

private theorem positive (w : Word) (d : Option Nat) (t : Nat)
    (u : mode d (t/20)=true) (v : t%20=16)
    (a : quiet (mode d) 0 (fuel w) t=true)
    (b : (walk (mode d) 0 (fuel w) t).testBit 8=true) : First (start d w) t := by
  have h := armed d w
  refine ⟨(h.alarm _).mpr ⟨u,v,?_⟩,scanned h.ready a⟩
  exact (h.ready.bit t).trans b

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem first : First (start guard [true]) 976 :=
  positive _ _ _ rfl rfl (by decide +kernel) (by decide +kernel)

theorem blank : ¬detector.eventually (start guard []) :=
  disabled (n:=50) (k:=1000) (armed guard []).ready (by decide +kernel) (by decide)

theorem zero : ¬detector.eventually (start guard [false]) :=
  disabled (n:=50) (k:=1000) (armed guard [false]).ready (by decide +kernel) (by decide)

theorem exact (w : Word) (h : w.length≤1) :
    detector.eventually ((encode guard).row w) ↔ FirstMark.marked w := by
  rw [mounted]
  match w with
  | [] =>
    rw [show FirstMark.marked [] ↔ False from
      (FirstMark.classification .blank).trans (by decide)]
    exact iff_false_intro blank
  | [false] =>
    rw [show FirstMark.marked [false] ↔ False from
      (FirstMark.classification .z).trans (by decide)]
    exact iff_false_intro zero
  | [true] => exact ⟨fun _ => ⟨1,FirstMark.made.2⟩,fun _ => ⟨_,first.1⟩⟩
  | _::_::_ => simp at h

theorem continuous_first : First (start none [true]) 976 :=
  positive _ _ _ rfl rfl (by decide +kernel) (by decide +kernel)

theorem again : detector.fires (run (start none [true]) 1536) :=
  ((armed none [true]).alarm 1536).mpr
    ⟨rfl,rfl,((armed none [true]).ready.bit 1536).trans (by decide +kernel)⟩

theorem false_alarm : ¬FirstMark.marked [false] ∧ First (start none [false]) 1296 :=
  ⟨fun h => (by decide : ¬FirstMark.yes .z=true) ((FirstMark.classification .z).mp h),
    positive _ _ _ rfl rfl (by decide +kernel) (by decide +kernel)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Rearm.Trial
