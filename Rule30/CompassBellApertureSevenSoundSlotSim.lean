import Rule30.CompassBellApertureSevenSoundSlotDiagnostic

/-! Positive command durations and a two-cell all-tick detector
on the literal SparseTag program. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Transfer
open Rotor.Front.Pair.Compass.Queue
open SparseTag (Bits)

def scene (v : Bits) (i : Nat) := run (physical v) (start v i)

inductive Rel : CTS.Config SparseTag.program → Row → Prop where
  | read (a : Data) (p : Nat) (l : p≤a.m) (b : Bool) (i : Nat) (h : (a.pair p l).Live b i) :
      Rel ((a.pair p l).tape b i) (scene (a.raw p b) i)

def sim : Simulation (@CTS.next SparseTag.program) SparseTag.target.marked Two.alarm where
  Rel := Rel
  finish := by
    intro s x r g
    cases r with
    | read a p l b i h =>
      obtain ⟨t,e,_,u⟩ := (a.during p l b h).mp g
      refine ⟨t-start (a.raw p b) i,?_⟩
      rw [scene,←run_add,Nat.add_sub_of_le e]
      exact u
  advance := by
    intro s x r g
    cases r with
    | read a p l b i h =>
      have y := a.rises p l b h
      have z := (a.pair p l).nextLive h g
      refine ⟨start (a.raw p b) (i+1)-start (a.raw p b) i,by omega,?_,?_⟩
      · have e : CTS.next ((a.pair p l).tape b i)=(a.pair p l).tape b (i+1) :=
          (Flare.Focus.Path.successor ..).symm
        rw [e,scene,←run_add,Nat.add_sub_of_le (Nat.le_of_lt y)]
        exact .read _ _ _ _ _ z
      intro j e f
      rw [scene,←run_add] at f
      exact g ((a.during p l b h).mpr ⟨_,Nat.le_add_right _ _,by omega,f⟩)

private theorem beginning (P : Nat) (q : CTS.Program) (v : Bits) (x : Row) :
    run x (Envelope.stamp P q v 0)=x := by
  simp [Envelope.stamp,Flare.Focus.Path.elapsed,Flare.Focus.Path.state,iterateSource,CTS.initial,run]

theorem original (v : Bits) : scene v 0=physical v := beginning _ _ _ _

namespace Data
variable (a : Data) (p : Nat) (l : p≤a.m) (b : Bool)
include l

theorem init :
    sim.Rel (CTS.initial SparseTag.program (a.raw p b)) (code.row (a.raw p b)) := by
  rw [encoded,←original]
  exact Rel.read a p l b 0 (fun _ => Nat.zero_le _)

theorem correct :
    (Two.alarm.eventually (code.row (a.raw p b)) ↔
      SparseTag.Reaches (CTS.initial SparseTag.program (a.raw p b))) ∧
    (Two.alarm.eventually (code.row (a.raw p b)) ↔ b=true) :=
  ⟨(sim.correct (a.init p l b)).symm,
    (sim.correct (a.init p l b)).symm.trans (a.source p b l)⟩

end Data
end Rule30.Watched.Control.Seven.Edge.Sound.Transfer
