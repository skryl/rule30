import Rule30.DoubleRelayBobbinTrackLatchPulse

/-! Editable Latch payload 010. Following a selector sweep, a true
letter emits 0100 and a false emits 0, with one leading zero.
An interval of missing copies contracts by four or causes a phase
change that erases all remaining copies. With no interval the
nonempty copies return exactly every two sweeps. -/
namespace Rule30.TrackLyric.Interval
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave (State Machine)
set_option Elab.async false
set_option maxHeartbeats 1100000

def payload : Word := [false,true,false]
def step := Latch.machine payload
def turn (p : Bool) (w : Word) := step.turn (p,w)
def add (f : Word → Word) (s : State) : State := (s.1,f s.2)
def gap (b : Nat) (w : Word) := Z b ++ w

def four : Nat → Word → Word
  | 0,w => w
  | a+1,w => false::false::true::false::four a w

def two : Nat → Word → Word
  | 0,w => w
  | a+1,w => false::true::two a w

def block (a b c : Nat) := four a (gap b (four c [false]))
def middle (a b c : Nat) := two a (gap b (two c [false]))

theorem gapAdd (b c : Nat) (w : Word) : gap (b+c) w=gap b (gap c w) := by
  rw [gap,Z_add,List.append_assoc];rfl

theorem gapZero (b c : Nat) : gap b (Z c)=Z (b+c) := (Z_add _ _).symm

theorem compress (a : Nat) (w : Word) :
    turn false (four a w)=add (two a) (turn false w) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change add (two 1) (turn false (four a w))=_
    rw [ih];rfl

theorem expand (a : Nat) (w : Word) :
    turn true (two a w)=add (four a) (turn true w) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change add (four 1) (turn true (two a w))=_
    rw [ih];rfl

theorem halveGap (p : Bool) (n : Nat) (w : Word) :
    turn p (gap (2*n) w)=add (gap n) (turn p w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm _ 2,gapAdd]
    have z : turn p (gap 2 (gap (2*n) w))=add (gap 1) (turn p (gap (2*n) w)) := by
      cases p <;> rfl
    rw [z,ih,Nat.add_comm n 1]
    simp only [add,gapAdd]

theorem eraseFour (a : Nat) (w : Word) :
    turn true (four a w)=add (gap (2*a)) (turn true w) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change add (gap 2) (turn true (four a w))=_
    rw [ih,Nat.mul_succ,Nat.add_comm _ 2]
    simp only [add,gapAdd]

theorem eraseTwo (a : Nat) (w : Word) :
    turn false (two a w)=add (gap a) (turn false w) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change add (gap 1) (turn false (two a w))=_
    rw [ih,Nat.add_comm a 1]
    simp only [add,gapAdd]

theorem shiftedFour (c : Nat) :
    turn false (false::four c [false])=(false,Z (2*c+1)) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change add (gap 2) (turn false (false::four c [false]))=_
    rw [ih,show 2*(c+1)+1=2+(2*c+1) by omega]
    exact Prod.ext rfl (gapZero _ _)

theorem shiftedTwo (c : Nat) :
    turn true (false::two c [false])=(true,Z (c+1)) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change add (gap 1) (turn true (false::two c [false]))=_
    rw [ih,show c+1+1=1+(c+1) by omega]
    exact Prod.ext rfl (gapZero _ _)

theorem evenFirst (a n c : Nat) :
    turn false (block a (2*n) c)=(true,middle a n c) := by
  rw [block,compress,halveGap,compress]
  rfl

theorem evenSecond (a n c : Nat) :
    turn true (middle a (2*n) c)=(false,block a n c) := by
  rw [middle,expand,halveGap,expand]
  rfl

theorem oddFirst (a n c : Nat) :
    turn false (block a (2*n+1) c)=(false,two a (Z (n+(2*c+1)))) := by
  rw [block,compress,gapAdd,halveGap]
  change add _ (add _ (turn false (false::four c [false])))=_
  rw [shiftedFour]
  exact Prod.ext rfl (congrArg (two a) (gapZero _ _))

theorem oddSecond (a n c : Nat) :
    turn true (middle a (2*n+1) c)=(true,four a (Z (n+(c+1)))) := by
  rw [middle,expand,gapAdd,halveGap]
  change add _ (add _ (turn true (false::two c [false])))=_
  rw [shiftedTwo]
  exact Prod.ext rfl (congrArg (four a) (gapZero _ _))

end Rule30.TrackLyric.Interval
