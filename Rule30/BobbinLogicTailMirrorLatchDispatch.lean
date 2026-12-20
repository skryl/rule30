import Rule30.BobbinLogicTailMirrorLatchLogic

/-! The branch result is a literal stored high in the original
source. Read it with Cell, then consume the returned copy before
entering the requested successor state. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch
open Drift (Sends convert realizes flat)
set_option Elab.async false
set_option maxRecDepth 12000

def writeDigit (p d : Digit) : Tape :=
  List.replicate (d-p).val 3 ++ [0] ++ List.replicate (5-(d-p).val) 3
def writeState (p : Digit) (s : State) :=
  s.ones.flatMap (writeDigit p) ++ List.replicate (s.write-p).val 3

theorem state (p : Digit) (s : State) : send p (writeState p s)=s := by
  obtain ⟨q,u⟩ := s
  induction u with
  | nil =>
    exact (show ∀i j,send i (writeState i ⟨j,[]⟩)=⟨j,[]⟩ by decide +kernel) p q
  | cons d u ih =>
    change send p ((writeDigit p d++u.flatMap (writeDigit p))++_)=_
    rw [List.append_assoc,send.append]
    have e := (show ∀i j,send i (writeDigit i j)=⟨i,[j]⟩ by decide +kernel) p d
    rw [e]
    exact congrArg (pre _) ih

def offset (b : Bool) : Digit := if b then 3 else 2
def aligned (f : Bool → State) (b : Bool) : State :=
  ⟨2,writeState 2 ⟨2,writeState (offset b) (f b)⟩⟩
def dispatch (f : Bool → State) := Cell.program (aligned f)

theorem resume (b : Bool) (f : Bool → State) :
    turns (Cell.load b (dispatch f)) 16=f b := by
  rw [dispatch,show 16=14+2 by rfl,turns.add,Cell.query]
  change turn (send 2 (Cell.bit b++writeState 2 _))=_
  have a : send 2 (Cell.bit b)=⟨2,rail b⟩ := by cases b <;> rfl
  have c : send 2 (rail b)=⟨offset b,[]⟩ := by cases b <;> rfl
  rw [send.append,a]
  change turn (pre (rail b) (send 2 _))=_
  rw [state]
  change send 2 (rail b++_)=_
  rw [send.append,c]
  exact state _ _

def loader (op : Op) := convert (flat 17) (before op) []
def rear : Tape := flat 16++[0]
def finish (op : Op) (f : Bool → State) := convert (after op) rear (dispatch f)
def wired (op : Op) (a b : Bool) (f : Bool → State) :=
  loader op++center op a b++finish op f

theorem compute (op : Op) (a b : Bool) (f : Bool → State) :
    turns ⟨4,wired op a b f⟩ 17=Cell.load (eval op a b) (dispatch f) := by
  have g : Sends (flat 17) (wired op a b f) rear
      (Cell.bit (eval op a b)++dispatch f) :=
    ((realizes _ _ [] (by cases op <;> rfl)).join (execute op a b)).join
      (realizes _ _ _ (by cases op <;> rfl))
  have h := Scale.closes (p:=4) (q:=0) (a:=wired op a b f) (i:=flat 17)
    (by rw [g.1];rfl)
  rw [g.2] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch
