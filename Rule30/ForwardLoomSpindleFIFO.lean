import Rule30.ForwardLoomSpindleMachine
import Rule30.ForwardLoomBobbinLogic

/-! Place d copies of P after every payload record. A return
that consumes P preserves all slots while sending P to the rear.
Each payload return rotates two or three slots and writes one
fresh complementary record at the tail. -/
namespace Rule30.ForwardLoom.Spindle
open Bobbin (P X Y consume copies popP popX popY source five stride)
open Bobbin.Logic (bit)
open HiddenTile.Ivy.Fifo (Word line)

def shift (three : Bool) := if three then Action.trio else Action.pair
def next (three : Bool) (s : Slots) := change (shift three) s
def first (d : Nat) (three : Bool) (s : Slots) :=
  bit s.a ++ copies P d ++ (if three then bit s.b ++ copies P d else [])
def last (three : Bool) (s : Slots) := if three then s.c else s.b
def queue (d : Nat) (three : Bool) (j : Nat) (s : Slots) : Word :=
  if j=0 then first d three s ++ bit (last three s) ++ copies P d
  else copies P (d+1-j) ++ first d three s ++ bit (last three s) ++ copies P (j-1)

def pace (d : Nat) (three : Bool) : Schedule :=
  fun k => if k%(d+1)=0 then shift three else .keep

theorem regular (d : Nat) (three : Bool) : Loop (pace d three) 0 (d+1) :=
  ⟨by omega,fun k _ => by rw [pace,pace,Nat.add_mod_right]⟩

theorem entry (d : Nat) (three : Bool) (s : Slots) :
    queue d three 0 s=first d three s ++ bit (last three s) ++ copies P d := by
  rw [queue,if_pos rfl]

theorem nextQueue (d : Nat) (three : Bool) (j : Nat) (s : Slots) :
    queue d three (j+1) s=copies P (d-j) ++ first d three s ++
      bit (last three s) ++ copies P j := by
  rw [queue,if_neg (by omega),Nat.add_sub_add_right,Nat.add_sub_cancel]

theorem wrap (d : Nat) (three : Bool) (s : Slots) :
    queue d three (d+1) s=queue d three 0 s := by
  rw [nextQueue,entry,Nat.sub_self,copies,List.nil_append]

theorem pop (v : Word) (b : Bool) : consume (bit b ++ v)=v ++ bit (!b) := by
  cases b
  · exact popX _
  exact popY _

theorem payload (d : Nat) (three : Bool) (s : Slots) :
    consume (queue d three 0 s)=queue d three 1 (next three s) := by
  rw [entry,nextQueue]
  cases three <;> simp [first,last,next,shift,change,List.append_assoc,pop,copies]

theorem hold {d j : Nat} (l : j<d) (three : Bool) (s : Slots) :
    consume (queue d three (j+1) s)=queue d three (j+1+1) s := by
  rw [nextQueue,nextQueue,show d-j=d-(j+1)+1 by omega,
      copies,copies.back P j]
  simp only [List.append_assoc,popP]

theorem process (d : Nat) (three : Bool) (k : Nat) (s : Slots) :
    consume (queue d three (k%(d+1)) s)=
      queue d three ((k+1)%(d+1)) (change (pace d three k) s) := by
  have l := Nat.mod_lt k (show 0<d+1 by omega)
  have h : ∀s,queue d three ((k+1)%(d+1)) s=queue d three (k%(d+1)+1) s := by
    intro v
    rw [←Nat.mod_add_mod]
    by_cases b : k%(d+1)=d
    · rw [b,Nat.mod_self,wrap]
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [h,pace]
  cases e : k%(d+1) with
  | zero => rw [if_pos rfl];exact payload _ _ _
  | succ j => rw [if_neg (by omega)];exact hold (by omega) _ _

theorem exact (d : Nat) (three : Bool) (s : Slots) (k : Nat) :
    line source (queue d three 0 s) (5*k)=
      queue d three (k%(d+1)) (eval (pace d three) s k) := by
  induction k with
  | zero => rw [Nat.zero_mod];rfl
  | succ k ih => rw [five,ih,process,eval]

end Rule30.ForwardLoom.Spindle
