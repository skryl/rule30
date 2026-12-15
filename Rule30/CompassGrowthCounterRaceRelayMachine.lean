import Rule30.CompassGrowthCounterRaceRelayWalk

/-!
One fixed, ordinary two-counter table. Transfer all of Y into
X, transfer all of X back while toggling a parity bit in the
control, then stop or grow forever. Each continuing leg ends
with a bonus increment and changes direction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay

inductive Phase where
  | test (odd : Bool)
  | move (fromX : Bool)
  deriving DecidableEq, Repr

inductive Label where
  | down | credit
  | back (s : Phase) | give (s : Phase)
  | bonus (fromX : Bool) | stop
  deriving DecidableEq, Repr

def fromX : Phase → Bool
  | .test _ => true
  | .move d => d

def flip : Phase → Phase
  | .test r => .test (!r)
  | .move d => .move d

def exit : Phase → Label
  | .test false => .stop
  | .test true => .bonus true
  | .move d => .bonus d

def program : Label → Two.Instr Label
  | .down => .decY .credit (.back (.test false))
  | .credit => .incX .down
  | .back s => if fromX s then .decX (.give s) (exit s) else .decY (.give s) (exit s)
  | .give s => if fromX s then .incY (.back (flip s)) else .incX (.back (flip s))
  | .bonus d => if d then .incY (.back (.move false)) else .incX (.back (.move true))
  | .stop => .halt

abbrev State := Two.Config Label
abbrev single := Two.step program
abbrev done := Two.stopped program

def parity (i : Nat) := decide (i%2=1)
def decision (i : Nat) := Phase.test (parity i)

def frame (d : Bool) (pc : Label) (u v : Nat) : State :=
  ⟨pc,if d then u else v,if d then v else u⟩

def down (y i : Nat) : State := ⟨.down,i,y-i⟩
def creditAt (y i : Nat) : State := ⟨.credit,i,y-i-1⟩
def back (s : Phase) (y i : Nat) := frame (fromX s) (.back s) (y-i) i
def give (s : Phase) (y i : Nat) := frame (fromX s) (.give s) (y-i-1) i
def bonus (d : Bool) (y : Nat) := frame d (.bonus d) 0 y
def stop (y : Nat) : State := ⟨.stop,0,y⟩

variable {y i : Nat} (s : Phase)

theorem parity_amount (n : Nat) (b : Bool) : parity (amount n b)=(!b) := by
  cases b <;> simp [amount,parity] <;> omega

theorem turn (i : Nat) : flip (decision i)=decision (i+1) := by
  dsimp only [decision,flip]
  congr 1
  by_cases h : i%2=1
  · rw [parity,parity,decide_eq_true h,decide_eq_false (by omega)];rfl
  rw [parity,parity,decide_eq_false h,decide_eq_true (by omega)];rfl

theorem down_step (h : i<y) : single (down y i)=creditAt y i := by
  simp [single,Two.step,program,down,creditAt,Nat.sub_ne_zero_of_lt h]

theorem credit_step (y i : Nat) : single (creditAt y i)=down y (i+1) := by
  rw [single,Two.step,creditAt,program,down]
  dsimp only
  rw [show y-i-1=y-(i+1) by omega]

theorem empty_step (y : Nat) : single (down y y)=back (decision 0) y 0 := by
  simp [single,Two.step,program,down,back,decision,parity,frame,fromX]

theorem back_step (h : i<y) : single (back s y i)=give s y i := by
  cases e : fromX s <;> simp [single,Two.step,program,back,give,frame,e,Nat.sub_ne_zero_of_lt h]

theorem give_step (y i : Nat) : single (give s y i)=back (flip s) y (i+1) := by
  have a : fromX (flip s)=fromX s := by cases s <;> rfl
  cases e : fromX s <;> simp [single,Two.step,program,give,back,frame,e,a,Nat.sub_sub]

theorem stop_step (y : Nat) : single (back (.test false) y y)=stop y := by
  simp [single,Two.step,program,back,frame,fromX,exit,stop]

theorem grow_step (y : Nat) : single (back (.test true) y y)=bonus true y := by
  simp [single,Two.step,program,back,frame,fromX,exit,bonus]

theorem move_step (d : Bool) (y : Nat) : single (back (.move d) y y)=bonus d y := by
  cases d <;> simp [single,Two.step,program,back,frame,fromX,exit,bonus]

theorem bonus_step (d : Bool) (y : Nat) :
    single (bonus d y)=back (.move (!d)) (y+1) 0 := by
  cases d <;> rfl

theorem live (c : State) : done c ↔ c.pc=.stop := by
  unfold done Two.stopped
  cases c.pc <;> simp [program] <;> split <;> simp

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
