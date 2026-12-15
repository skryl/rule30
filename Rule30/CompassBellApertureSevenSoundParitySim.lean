import Rule30.CompassBellApertureSevenSoundParityFlip

/-! After a negative consumes its generated zero the original
queue remains empty. The detector stays quiet indefinitely. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Balance
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry.Canal.Latch
open SparseTag (Bits)

def scene (v : Bits) (i : Nat) := run (physical v) (start v i)

inductive Rel : CTS.Config Parity.prog → Row → Prop where
  | read {v : Bits} {b : Bool} (h : Final v b) (i : Nat) (l : i≤visits v) :
      Rel (source v i) (scene v i)
  | empty {s : CTS.Config Parity.prog} {x : Row} (e : s.tape=[])
      (q : ¬Two.alarm.eventually x) : Rel s x

private theorem quiet {x : Row} (q : ¬Two.alarm.eventually x) (t : Nat) :
    ¬Two.alarm.eventually (run x t) := by
  rintro ⟨u,h⟩
  rw [←run_add] at h
  exact q ⟨_,h⟩

private theorem dead (s : CTS.Config Parity.prog) (e : s.tape=[]) :
    (CTS.next s).tape=[] := by rw [CTS.next,e];exact e

def sim : Simulation (@CTS.next Parity.prog) Parity.goal.marked Two.alarm where
  Rel := Rel
  finish := by
    intro s x r g
    cases r with
    | @read v b h i l =>
      obtain ⟨t,u,_,a⟩ := (h.during l).mp g
      refine ⟨t-start v i,?_⟩
      rw [scene,←run_add,Nat.add_sub_of_le u]
      exact a
    | empty e _ =>
      have y := g.2
      rw [e] at y
      contradiction
  advance := by
    intro s x r g
    cases r with
    | @read v b h i l =>
      have a := h.rises l
      refine ⟨start v (i+1)-start v i,by omega,?_,?_⟩
      · rw [scene,←run_add,Nat.add_sub_of_le (Nat.le_of_lt a)]
        rcases Nat.lt_or_eq_of_le l with y|rfl
        · have e : CTS.next (source v i)=source v (i+1) := (Flare.Focus.Path.successor ..).symm
          rw [e]
          exact .read h _ y
        have e := Bool.eq_false_iff.mpr (fun z => g (h.answerAt.mpr z))
        subst b
        rw [h.ends]
        exact .empty rfl (quiet h.silent.2.2 _)
      intro j e f
      rw [scene,←run_add] at f
      exact g ((h.during l).mpr ⟨_,Nat.le_add_right _ _,by omega,f⟩)
    | empty e q =>
      exact ⟨1,by decide,.empty (dead _ e) (quiet q _),fun j _ y => q ⟨_,y⟩⟩

theorem Final.init {v : Bits} {b : Bool} (h : Final v b) :
    sim.Rel (Parity.initial v) (code.row v) := by
  have z : scene v 0=physical v := by
    simp [scene,start,Envelope.stamp,Flare.Focus.Path.elapsed,Flare.Focus.Path.state,
      iterateSource,CTS.initial,run]
  rw [encoded,←z]
  exact Rel.read h _ (Nat.zero_le _)

theorem correct (d : Nat) (w : Bits) :
    (Two.alarm.eventually (code.row (raw d w)) ↔ Parity.marked (raw d w)) ∧
    (Parity.marked (raw d w) ↔ Parity.parity w=true) :=
  ⟨(sim.correct (valid d w).init).symm,(valid d w).decision⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Balance
