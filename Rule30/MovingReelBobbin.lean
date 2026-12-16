import Rule30.ForwardLoomBobbinCompare

/-!
A four-3 operand and a five-3 operand of Bobbin's substitution.
The five-3 base is neutral at the end of a pass. Losing it lets
the remaining left operand peel all the way to exhaustion.
-/
namespace Rule30.MovingReel.Peel
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Depth
open HiddenTile.Ivy.Fifo (Word line)

/-- A second, independently chosen, depth. -/
def right : Nat → Word
  | 0 => [true,true,true,true,true]
  | n+1 => lift (right n)

def pairAt (i j : Nat) := State.mk 0 (digits (tree i)++digits (right j))
def alone (i : Nat) := State.mk 0 (digits (tree i))
def leftTags (i : Nat) := tags (tree i)
def rightTags (j : Nat) := tags (right j)++tail
def input (i j : Nat) := load (leftTags i++rightTags j)

theorem install (i j : Nat) : turns (scan 0 (input i j)) 2=pairAt i j := by
  rw [input,leftTags,rightTags,tags,tags,←List.append_assoc,←List.flatMap_append,←tags,
    ←test,readTags,digits,List.map_append]
  rfl

theorem positive (j : Nat) : right j≠[] := by
  induction j with
  | zero => exact List.cons_ne_nil _ _
  | succ j ih =>
    rw [right]
    cases e : right j with
    | nil => contradiction
    | cons b u => cases b <;> exact List.cons_ne_nil _ _

theorem advance (i j : Nat) : turn (pairAt (i+1) (j+1))=pairAt i j := by
  change send 0 (digits (lift (tree i))++digits (lift (right j)))=_
  rw [send.append,(decode _).1,(decode _).1]
  rfl

theorem discharged (i : Nat) : turn (pairAt (i+1) 0)=alone i := by
  change send 0 (digits (lift (tree i))++digits (right 0))=_
  rw [send.append,(decode _).1,show send 0 (digits (right 0))=⟨0,[]⟩ from rfl]
  simp [pre,alone]

theorem finish : turn (pairAt 0 0)=⟨4,[]⟩ := rfl

theorem escape (j : Nat) : turn (pairAt 0 (j+1))=⟨4,escaped (right j)⟩ := by
  change send 0 (digits base++digits (lift (right j)))=_
  rw [send.append,show send 0 (digits base)=⟨4,[]⟩ from rfl,(decode _).2]
  rfl

theorem peelAlone (i n : Nat) : turns (alone (i+n)) n=alone i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ,Nat.add_comm n 1,turns.add]
    change turns (turn (alone (i+n+1))) n=_
    rw [show turn (alone (i+n+1))=alone (i+n) from (decode _).1,ih]

theorem peeled (i j n : Nat) : turns (pairAt (i+n) (j+n)) n=pairAt i j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ,Nat.add_succ,Nat.add_comm n 1,turns.add]
    change turns (turn (pairAt (i+n+1) (j+n+1))) n=_
    rw [advance,ih]

theorem together {i j n : Nat} (a : n≤i) (b : n≤j) :
    turns (pairAt i j) n=pairAt (i-n) (j-n) := by
  simpa only [Nat.sub_add_cancel a,Nat.sub_add_cancel b] using peeled (i-n) (j-n) n

theorem remaining {i j n : Nat} (a : j<n) (b : n≤i) :
    turns (pairAt i j) n=alone (i-n) := by
  have e : turns (pairAt i j) (j+1)=alone (i-j-1) := by
    rw [turns,together (by omega) (Nat.le_refl _),Nat.sub_self,
      show i-j=i-j-1+1 by omega,discharged,Nat.add_sub_cancel]
  have h := peelAlone (i-n) (n-(j+1))
  rw [show i-n+(n-(j+1))=i-j-1 by omega] at h
  rw [←h,←e,←turns.add,show j+1+(n-(j+1))=n by omega]

theorem ready {i j : Nat} (a : j≤i) : turns (pairAt i j) (i+1)=⟨4,[]⟩ := by
  rw [turns]
  rcases Nat.eq_or_lt_of_le a with h|h
  · subst j
    rw [together (Nat.le_refl _) (Nat.le_refl _),Nat.sub_self]
    exact finish
  rw [remaining h (Nat.le_refl _),Nat.sub_self]
  rfl

theorem permanent {i j n : Nat} (a : i<j) :
    (turns (pairAt i j) n).ones≠[] := by
  intro h
  have e : drains (pairAt i j) := ⟨_,h⟩
  rw [ForwardLoom.Bobbin.Fifo.Depth.drop _ (i+1),turns,
    together (Nat.le_refl _) (by omega),Nat.sub_self,
    show j-i=j-i-1+1 by omega,escape] at e
  obtain ⟨k,l⟩ := e
  exact survives _ (allowed _ (positive _)) k l

theorem order (i j : Nat) : stops (input i j) ↔ j≤i := by
  rw [stops,halt,ForwardLoom.Bobbin.Fifo.Depth.drop _ 2,install]
  constructor
  · rintro ⟨n,h⟩
    exact Nat.le_of_not_gt fun a=>permanent a h
  exact fun a=>⟨i+1,by rw [ready a]⟩

end Rule30.MovingReel.Peel
