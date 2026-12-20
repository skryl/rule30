import Rule30.BobbinLogicReturnRaceRun
import Rule30.BobbinLogicMaskRise

/-! In this example each branch tests the updated value with a
different arbitrary mask. The test changes actual queue exhaustion. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Race
open Drift (Sends shifts)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

def route : Tape := [3,4,4,4,4,4,4,4,4,4,4,3,3,4]

theorem toSignal (n : Nat) :
    Sends route (Scale.unary n) route (shifts n) := by
  have e : shifts n=Action.rep [3] n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Action.rep,←ih,shifts,shifts,List.replicate_succ];rfl
  rw [e]
  apply Scale.copies
  apply Reel.sound
  decide +kernel

def dispatch (w : Tape) := Drift.command 4 route (Exact.key 4 ⟨0,w⟩)

theorem dispatched (w : Tape) (n : Nat) :
    turns (Scale.start (dispatch w) n) 15=⟨phase n,w⟩ := by
  have h := (Drift.written 4 route (Exact.key 4 ⟨0,w⟩)).run (toSignal n).1
  rw [(toSignal n).2] at h
  have e : turns (Scale.start (dispatch w) n) 14=
      ⟨4,Exact.key 4 ⟨0,w⟩++shifts n⟩ := h
  rw [turns,e,turn,send.append,Exact.unlock]
  change pre w (send 0 (shifts n))=_
  rw [Drift.moved,show ∀p : Digit,0+p=p by decide,pre,List.append_nil]

def trial (f : Digit → Bool) := dispatch (Reel.mask (Reel.index f))

theorem test (f : Digit → Bool) (n : Nat) :
    Reel.chosen (f (phase n)) (turns (Scale.start (trial f) n) 21) := by
  rw [trial,show 21=15+6 by rfl,turns.add,dispatched]
  exact Reel.select _ _

def result (f g : Digit → Bool) (x i j : Nat) :=
  (if i≤j then f else g) (phase (x+2*deadline i j))

theorem decided (f g : Digit → Bool) (x i j : Nat) :
    Reel.chosen (result f g x i j)
      (turns (load (trial f) (trial g) x i j) (6*deadline i j+6+21)) := by
  rw [turns.add,selected,result,output,choose]
  split <;> exact test _ _

theorem verdict (f g : Digit → Bool) (x i j : Nat) :
    (∃t,line source (literal (trial f) (trial g) x i j) t=[]) ↔ result f g x i j=true := by
  rw [Fifo.halt,installed,Depth.drop _ (6*deadline i j+6+21)]
  exact (decided f g x i j).verdict

theorem unlimited (f g : Digit → Bool) (x i j : Nat) (h : result f g x i j=false) (n : Nat) :
    let w := literal (trial f) (trial g) x i j
    n≤(Fifo.read w (stamp w (6*deadline i j+6+21+3*n))).ones.length := by
  dsimp only
  rw [Fifo.exact,installed,turns.add]
  have z := decided f g x i j
  rw [h] at z
  exact z.grows n

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Race
