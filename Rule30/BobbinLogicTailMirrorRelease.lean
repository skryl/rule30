import Rule30.BobbinLogicTailMirrorRetain

/-! Two independent suffix words can release a growing register.
Each suffix contributes one cursor advance on its final sweep.
Neither field includes the value of the other. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def higher (d : Digit) : Tape :=
  List.replicate ((d+1 : Digit).val) 3 ++ [0] ++ List.replicate (5-(d+1 : Digit).val) 3

def timer : Nat → Tape → Tape
  | 0,w => w
  | k+1,w => (timer k w).flatMap higher

def pulse (a : Bool) : Tape := if a then [3] else []
def mode (a b : Bool) : Digit := if a=b then if a then 1 else 4 else 0

theorem peel (w : Tape) : send 4 (w.flatMap higher)=⟨4,w⟩ := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    have h := (show ∀d,send 4 (higher d)=⟨4,[d]⟩ by decide +kernel) d
    rw [List.flatMap_cons,send.append,h]
    exact congrArg (pre [d]) ih

theorem join (k : Nat) (u v : Tape) : timer k (u++v)=timer k u++timer k v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [timer,ih,List.flatMap_append];rfl

variable {w : Tape}

theorem held (h : Over (Safe 4) w) (k : Nat) (v : Tape) :
    turns ⟨4,w++timer k v⟩ k=⟨4,(turns ⟨4,w⟩ k).ones++v⟩ := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_comm,turns.add,turns.add ⟨4,w⟩,Nat.add_comm 1 k]
    change turns (send 4 (w++timer (k+1) v)) k=⟨4,(turns (send 4 w) k).ones++v⟩
    rw [send.append,timer,steady h]
    change turns (pre _ (send 4 _)) k=_
    rw [peel]
    exact ih (closed (.inr rfl) h)

theorem steadyAt (h : Over (Safe 4) w) (k : Nat) :
    (turns ⟨4,w⟩ k).write=4 ∧ Over (Safe 4) (turns ⟨4,w⟩ k).ones := by
  induction k with
  | zero => exact ⟨rfl,h⟩
  | succ k ih =>
    rw [turns,turn,ih.1,steady ih.2]
    exact ⟨rfl,closed (.inr rfl) ih.2⟩

def alarm (k : Nat) (a : Bool) := timer k (pulse a)
def install (w : Tape) (k : Nat) (a b : Bool) : State :=
  ⟨4,w++(alarm k a++alarm k b)⟩

theorem release (h : Over (Safe 4) w) (k : Nat) (a b : Bool) :
    turns (install w k a b) (k+1)=⟨mode a b,(turns ⟨4,w⟩ (k+1)).ones⟩ := by
  have e : send 4 (pulse a++pulse b)=⟨mode a b,[]⟩ := by cases a <;> cases b <;> rfl
  obtain ⟨p,v⟩ := steadyAt h k
  rw [install,alarm,alarm,←join,turns,held h,turns,turn,turn,p]
  change send 4 (_++_)=_
  rw [send.append,steady v]
  change pre _ (send 4 _)=_
  rw [e,pre,List.append_nil]

def delay (n : Nat) := 3*n+2
def start (w : Tape) (n : Nat) (a b : Bool) := install w (delay n) a b
def tape (w : Tape) (n : Nat) (a b : Bool) := Energy.literal 4 (start w n a b).ones

theorem activated (h : Over Payload w) (n : Nat) (a b : Bool) :
    turns (start w n a b) (3*(n+1))=⟨mode a b,memory (n+1) w⟩ := by
  have g : Over (Safe 4) w := fun d e =>
    (show ∀d,Payload d → Safe 4 d by decide) d (h d e)
  have l : 3*(n+1)=delay n+1 := by unfold delay;omega
  rw [start,l,release g,←l,age h]

theorem binary (h : Over Payload w) (n : Nat) (a b : Bool) :
    let t := tape w n a b
    read t (stamp t (3*(n+1)))=⟨mode a b,memory (n+1) w⟩ := by
  dsimp only
  rw [Fifo.exact,tape,Energy.install]
  exact activated h n a b

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release
