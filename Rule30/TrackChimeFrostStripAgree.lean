import Rule30.TrackChimeFrostStripRails

/-! The sparse chain and the original preloaded circuit produce
identical writer states, flags and alarms for all time. -/
namespace Rule30.TrackChime.Frost.Strip
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

variable {p : CTS.Program}

structure Same (a b : Grid.Tile p) : Prop where
  bit : a.bit=b.bit
  tip : a.tip=b.tip
  reg : a.reg=b.reg
  msg : a.letter=b.letter

theorem compatible (l c r : Tile p) (a b d : Grid.Tile p) (x : Same l.1 a)
    (y : Same c.1 b) (z : Same r.1 d)
    (e : l.1.tip=true → (rule l c r).1.wires=(Grid.rule a b d).wires) :
    Same (rule l c r).1 (Grid.rule a b d) := by
  constructor
  · simp only [rule,Grid.rule,x.bit,y.bit,z.bit]
  · exact x.tip
  · simp only [rule,Grid.rule,Grid.store,x.bit,x.reg,x.msg,y.bit,y.reg,y.msg]
  by_cases h : l.1.tip=true
  · have g := e h
    simp only [rule,Grid.rule] at g
    simp only [rule,Grid.rule,send,Grid.deliver,h,←x.tip,if_true,g]
  simp only [rule,Grid.rule,send,Grid.deliver,←x.tip,if_neg h,
    y.bit,y.reg,z.bit,z.reg,z.msg]

variable (p : CTS.Program) (w : Word)
def reference := @Grid.inRow p (tape p w) (layout p w)

theorem initially (i : Int) : Same (seed p w i).1 (reference p w 0 i) := by
  change Same _ (@Grid.seed p (tape p w) (layout p w) i)
  constructor
  · simp only [seed,decoded,Grid.seed,row,layout]
  · simp only [seed,decoded,initialTip,Grid.seed]
  · rfl
  simp only [seed,decoded,initialTip,Grid.seed,decide_eq_true_eq,begin]

theorem referenceStep (t : Nat) (i : Int) :
    reference p w (t+1) i=Grid.rule (reference p w t (i-1)) (reference p w t i)
      (reference p w t (i+1)) := rfl

theorem same (t : Nat) (i : Int) : Same (running p w t i).1 (reference p w t i) := by
  induction t generalizing i with
  | zero => exact initially _ _ _
  | succ t ih =>
    rw [next,referenceStep]
    refine compatible _ _ _ _ _ _ (ih _) (ih _) (ih _) ?_
    intro h
    rw [front,decide_eq_true_eq] at h
    rw [←next,←referenceStep,show i=↑(t+1:Nat) by omega,wired _ _ _ (by omega)]
    exact (@Grid.wired p (tape p w) (layout p w) (t+1)).symm

def alarm {p : CTS.Program} (x : Tile p) := Grid.heard x.1

theorem readout (t : Nat) (i : Int) :
    alarm (running p w t i)=Grid.heard (reference p w t i) := by
  simp only [alarm,Grid.heard,(same p w t i).msg]

theorem repeated (cut : Nat) :
    (∃t,cut≤t ∧ alarm (running p w t 0)=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  simp only [readout]
  exact (@Grid.repeated p (tape p w) (layout p w) cut).trans (warm p w)

theorem result :
    (∃t,alarm (running p w t 0)=true) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  simpa using repeated p w 0

end Rule30.TrackChime.Frost.Strip
