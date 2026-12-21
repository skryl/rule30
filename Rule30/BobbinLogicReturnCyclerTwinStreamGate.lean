import Rule30.BobbinLogicReturnCyclerTwinStreamBudget

/-! Spend five count trains to choose a binary update. A marker
of five equal digits erases differently only at digit four. The
other four cases leave their entering histories unchanged. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
open Reel (ticks)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

def raise : Tape → Tape → Tape → Tape
  | p::s,q::t,w => Exact.key p ⟨q,raise s t w⟩
  | _,_,w => w

theorem raised {s t u v : Tape} (a b : Tape) (l : a.length=b.length)
    (i : Sends s u t v) :
    Sends (a++s) (raise a b u) (b++t) v := by
  induction a generalizing b with
  | nil => cases b with
    | nil => exact i
    | cons => simp at l
  | cons p a ih =>
    cases b with
    | nil => simp at l
    | cons q b =>
      exact (Sends.row (Exact.unlock p ⟨q,raise a b u⟩)).thenRun (ih b (Nat.succ.inj l))

def path : Bool → Tape
  | false => [0,4,4,3,0,1]
  | true => [4,4,3,0,1,0]

def clock (b : Bool) := zeros 4 ++ path b
def rest (b : Bool) := (clock b).tail

def left : Tape :=
  [3,4,1,1,1,0,0,1,4,2,0,0,0,0,1,2,2,2,2,0,2,2,2,0,0,0,0,1,2,1,1,1,1,2,0,3,3,1,4,3,1,1,4,3,3,1,1,1,4,1,0,0,0]
def right : Tape :=
  [1,1,1,3,3,1,2,2,0,0,0,0,2,2,3,3,3,4,1,4,3,1,1,1,2,2,0,0,0,0,1,1,1,1,2,1,1,1,4,4,3,1,2,2,0,3,0,0,3,3]
def start : Bool → Tape
  | false => [1,1,1,0,0,0]
  | true => [0,2,2,0,0,0]
def finish : Bool → Tape
  | false => [0,2,2,2,2,0,0]
  | true => [4,0,2,2,0,0,0]

def before := raise [0,0,0] [0,1,4] left
def after := raise [0,1] [0,0] right

theorem enter (b : Bool) : Sends (path b) left (start b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem exit (b : Bool) : Sends (finish b) right (path b ++ [0]) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem mark (d : Digit) :
    let b := d != 4
    Sends ([0,1,4]++start b) (ticks d 5) ([0,1]++finish b) [] := by
  dsimp only
  apply Reel.sound
  decide +revert +kernel

theorem fired (d : Digit) :
    let b := d != 4
    Sends (rest b) (before++ticks d 5++after) ((rest b).tail++[0]) [] := by
  let b := d != 4
  have l : Sends (rest b) before ([0,1,4]++start b) [] :=
    raised [0,0,0] _ rfl (enter b)
  have r : Sends ([0,1]++finish b) after ((rest b).tail++[0]) [] := by
    have j := raised [0,1] [0,0] rfl (exit b)
    rw [←List.append_assoc] at j
    exact j
  exact (l.join (mark d)).join r

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch
