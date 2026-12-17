import Rule30.BobbinLogicGateSource

/-! The input b emits 00100 on its first command. Clearing just that
new high, without deleting any bit or moving the cursor, changes the
subsequent output exactly as clearing b at the start would have done. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gate
open HiddenTile.Ivy.Fifo (line Word)
open Action (below)
set_option Elab.async false

def low (a : Bool) : Word := if a then [false] else []

def headPart (w : Tape) := children w ++ birth 2

def after (w : Tape) (a b : Bool) : Word :=
  headPart w ++ (if b then birth 1 else []) ++ low a

def edited (w : Tape) (a : Bool) : Word :=
  headPart w ++ [false,false,false,false,false] ++ low a

theorem arrival (w : Tape) (a b : Bool) :
    let x := tape w a b
    phase (stamp x 1)=4 ∧ line source x (stamp x 1)=after w a b := by
  dsimp only
  constructor
  · have d := congrArg State.write (install w a b)
    change (scan (phase 0) (tape w a b)).write=4 at d
    rw [scan.write] at d
    exact d
  rw [stamp,produced,Fifo.exact,install]
  change children (w++data a b)=_
  rw [children,List.flatMap_append]
  cases a <;> cases b <;> simp [data,after,headPart,low,children,List.append_assoc]
  all_goals rfl

theorem singleEdit (w : Tape) (a : Bool) :
    ∃x y : Word, after w a true=x++true::y ∧ edited w a=x++false::y := by
  refine ⟨headPart w++[false,false],[false,false]++low a,?_,?_⟩
  · simp only [after,if_pos rfl,List.append_assoc]
    rfl
  · simp only [edited,List.append_assoc]
    rfl

theorem sameRead (w : Tape) (a : Bool) :
    scan 4 (edited w a)=scan 4 (after w a false) := by
  have e (i : Digit) : scan i [false,false,false,false,false]=⟨i,[]⟩ := by decide +revert
  simp only [edited,after,if_neg (by decide : false≠true),List.append_nil,List.append_assoc]
  rw [scan.append,scan.append 4 (headPart w) (low a),scan.append _ [false,false,false,false,false],e]
  rfl

theorem fresh {w : Tape} {f : Goal} (h : Drives w f) (a : Bool) :
    let x := tape w a true
    let t := stamp x 1
    (∃u v : Word,line source x t=u++true::v ∧ edited w a=u++false::v) ∧
    turns (scan (phase t) (edited w a)) 3 =
      ⟨endAt false (f a false),below w (path a false)++[f a false]⟩ := by
  dsimp only
  rw [(arrival w a true).2,(arrival w a true).1,sameRead,←(arrival w a false).2,
    ←(arrival w a false).1]
  refine ⟨singleEdit w a,?_⟩
  change turns (read (tape w a false) (stamp (tape w a false) 1)) 3=_
  rw [Fifo.exact,install,←turns.add]
  exact writeback h a false

end Rule30.ForwardLoom.Bobbin.Fifo.Gate
