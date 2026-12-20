import Rule30.BobbinLogicReturnRebase
import Rule30.BobbinLogicReel

/-! A single dormant 2 scales into one to six copies of a charged
base-five unit, up to equality on the very next ordinary sweep.
The equality holds at every entering phase and within any context. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Rebase
open Drift (Sends)
open Action (rep)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def unit : Tape := [3,0,0,0,0,0]
def scalar (m : Fin 6) := m.val+1

def history (m : Fin 6) : Tape :=
  [[3,3,4,4,3,2,4,4,4,1,4,0],
   [3,3,2,4,4,4,4,4,2,4,4,4,1,0,4,4,1,3,0],
   [3,4,4,4,3,2,3,4,4,4,4,4,4,4,3,2,4,1,4,3,0,4,4,2,2,1,4,0,4,4,4,4,1,1,4,4,4,4,4,1,2,2,4,4,4,1,4,0],
   [3,2,2,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,3,2,4,4,4,4,4,2,4,4,4,1,0,4,4,1,3,0],
   [3,3,4,4,4,4,4,4,4,3,4,3,4,4,4,2,3,0,2,2,2,4,2,3,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,0],
   [3,2,4,3,4,4,4,2,4,4,4,4,2,4,4,1,1,1,3,3,0,1,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,0]][m.val]!

def image (m : Fin 6) : Tape :=
  [[2,2,3,0,0,0],
   [2,2,2,3,0,0,2,2,2,2,3,0],
   [2,2,3,0,0,0,2,2,3,0,0,0,2,2,3,0,0,0],
   [2,2,2,3,0,0,2,2,2,2,3,0,2,2,2,3,0,0,2,2,2,2,3,0],
   [2,2,2,2,2,3,2,2,2,2,2,3,2,2,2,2,2,3,2,2,2,2,2,3,2,2,2,2,2,3],
   [2,2,2,2,2,3,2,2,2,2,2,3,2,2,2,2,2,3,2,2,2,2,2,3,2,2,2,2,2,3,2,2,2,2,2,3]][m.val]!


theorem grow (m : Fin 6) : Sends (history m) [2] (history m) (image m) := by
  apply Reel.sound
  decide +revert +kernel

theorem normalized (m : Fin 6) (p : Digit) :
    send p (image m)=send p (rep unit (scalar m)) := by
  decide +revert +kernel

theorem many (m : Fin 6) (n : Nat) (p : Digit) :
    send p (rep (image m) n)=send p (rep unit (scalar m*n)) := by
  rw [Action.rep.mul]
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [rep,rep,send.append,normalized,send.append,ih]

theorem inside (m : Fin 6) (n : Nat) (p : Digit) (x y : Tape) :
    send p (x ++ (rep (image m) n ++ y))=
      send p (x ++ (rep unit (scalar m*n) ++ y)) := by
  rw [send.append,send.append _ x,send.append,many,send.append]

theorem stretch (m : Fin 6) (n : Nat) :
    Sends (history m) (rep [2] n) (history m) (rep (image m) n) :=
  Fifo.Scale.copies (grow m) n

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Rebase
