import Rule30.BobbinLogicReturnPort

/-! A generated phase-three command releases the stored continuation.
The same page is used for all input depths. Installation is the only
intervention. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def signal : Nat → Word
  | 0 => [true]
  | n+1 => Depth.lift (signal n)

def start (x y : State) (n : Nat) (b : Bool) : State :=
  ⟨0,Depth.digits (signal n)++page x y b⟩

theorem tick (x y : State) (n : Nat) (b : Bool) :
    turn (start x y (n+1) b)=start x y n (!b) := by
  change send 0 (Depth.digits (Depth.lift (signal n))++page x y b)=_
  rw [send.append,(Depth.decode _).1,show (⟨0,Depth.digits (signal n)⟩ : State).write=0 by rfl,
    hold]
  rfl

theorem before (x y : State) (n k : Nat) (b : Bool) :
    turns (start x y (n+k) b) k=start x y n (if k%2=0 then b else !b) := by
  induction k generalizing b with
  | zero => rfl
  | succ k h =>
    rw [Nat.add_succ,Nat.add_comm k 1,turns.add]
    change turns (turn (start x y (n+k+1) b)) k=_
    rw [tick,h]
    rcases show k%2=0 ∨ k%2=1 by omega with e|e
    · rw [if_pos e,if_neg (show (1+k)%2≠0 by omega)]
    rw [if_neg (show k%2≠0 by omega),if_pos (show (1+k)%2=0 by omega),Bool.not_not]

def program (x y : State) (n : Nat) := Energy.literal 0 (start x y n false).ones

theorem emitted (x y : State) (n : Nat) :
    let w := program x y n
    read w (stamp w n)=⟨0,3::page x y (decide (n%2=1))⟩ := by
  dsimp only
  rw [Fifo.exact,program,Energy.install]
  have h := before x y 0 n false
  rw [Nat.zero_add] at h
  change turns (start x y n false) n=_
  rw [h]
  rcases show n%2=0 ∨ n%2=1 by omega with e|e <;> rw [e] <;> rfl

theorem choose (x y : State) (n : Nat) :
    turns (scan 0 (program x y n)) (n+6)=if n%2=1 then y else x := by
  have h := emitted x y n
  dsimp only at h
  rw [Fifo.exact] at h
  rw [turns.add,h]
  have a (w : Tape) : turn ⟨0,3::w⟩=turn ⟨1,w⟩ := by
    change send 0 (3::w)=_
    rw [send.cons];rfl
  rw [show 6=1+5 by rfl,turns.add]
  change turns (turn ⟨0,3::page x y (decide (n%2=1))⟩) 5=_
  rw [a]
  have g := fire x y (decide (n%2=1))
  rw [show 6=1+5 by rfl,turns.add] at g
  simp only [decide_eq_true_eq] at g
  exact g

theorem result (x y : State) (n : Nat) :
    (∃t,line source (program x y n) t=[]) ↔ drains (if n%2=1 then y else x) := by
  rw [Fifo.halt,Depth.drop _ (n+6),choose]

end Rule30.ForwardLoom.Bobbin.Fifo.Return
