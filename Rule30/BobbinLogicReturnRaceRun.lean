import Rule30.BobbinLogicReturnRaceStep

/-! Independent unrestricted inputs, no budget and no tie. The
winner launches its own continuation with a live unary register.
The binary orbit reaches the exact selected source state. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Race
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

def deadline (i j : Nat) := min (2*i) (2*j+1)
def choose (u v : Tape) (i j : Nat) := if i≤j then u else v
def load (u v : Tape) (x i j : Nat) := state u v x (2*i) (2*j+1)
def output (u v : Tape) (x i j : Nat) :=
  Scale.start (choose u v i j) (x+2*deadline i j)

theorem selected (u v : Tape) (x i j : Nat) :
    turns (load u v x i j) (6*deadline i j+6)=output u v x i j := by
  unfold load output choose deadline
  split
  · rw [Nat.min_eq_left (by omega)]
    exact before _ _ _ _ _ (by omega)
  rw [Nat.min_eq_right (by omega)]
  exact after _ _ _ _ _ (by omega)

def literal (u v : Tape) (x i j : Nat) :=
  Energy.literal 4 (load u v x i j).ones

theorem installed (u v : Tape) (x i j : Nat) :
    scan 0 (literal u v x i j)=load u v x i j :=
  Energy.install _ _

theorem binary (u v : Tape) (x i j : Nat) :
    let w := literal u v x i j
    Fifo.read w (stamp w (6*deadline i j+6))=output u v x i j := by
  dsimp only
  rw [Fifo.exact,installed,selected]

theorem exhausted (u v : Tape) (x i j : Nat) :
    (∃t,line source (literal u v x i j) t=[]) ↔ drains (output u v x i j) := by
  rw [Fifo.halt,installed,Depth.drop _ (6*deadline i j+6),selected]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Race
