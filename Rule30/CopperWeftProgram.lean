import Rule30.CopperWeftSplit

/-! A variable number of swaps leaves every register value unchanged. The spacings depend only on the number of operations so far. -/
namespace Rule30.Copper.Weft
open ForwardLoom.Switch
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
set_option Elab.async false

abbrev Script := List Command

def next (p : Nat) := 23*p+4

/-- Number of raw operations before the next command after n logical commands.
p is the number of raw operations already complete. -/
def count : Nat → Nat → Nat
  | p,0 => p
  | p,l+1 => count (next p) l

def padded : Nat → Script → Tape
  | _,[] => []
  | p,f::u => idle (22*p)++block f++padded (next p) u

def full (p : Nat) (u : Script) := idle p++padded p u
def single (p : Nat) (f : Command) (l : Nat) :=
  (idle (23*p)++block f)++idle (count (next p) l-next p)

theorem countBound (p l : Nat) : p≤count p l := by
  induction l generalizing p with
  | zero => exact Nat.le_refl _
  | succ l ih =>
    rw [count]
    have v := ih (next p)
    unfold next at *;omega

theorem size (p : Nat) (u : Script) : p+(padded p u).length=count p u.length := by
  induction u generalizing p with
  | nil => simp [padded,count]
  | cons f u ih =>
    rw [List.length_cons,count,←ih,padded,List.length_append,List.length_append,
      idleSize,(block_spec _).1]
    unfold next;omega

theorem fullSize (p : Nat) (u : Script) : (full p u).length=count p u.length := by
  rw [full,List.length_append,idleSize,size]

theorem concat (p : Nat) (u v : Script) :
    padded p (u++v)=padded p u++padded (count p u.length) v := by
  induction u generalizing p with
  | nil => rfl
  | cons f u ih =>
    rw [List.cons_append,List.length_cons,padded,padded,count,ih]
    simp only [List.append_assoc]

theorem neutral (p : Nat) (b : State) : (idle (22*p)).foldl act b=b := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [Nat.mul_succ,idlePlus,List.foldl_append,ih]
    cases b <;> rfl

theorem effect (p : Nat) (u : Script) (b : State) :
    (padded p u).foldl act b=u.foldl applyTo b := by
  induction u generalizing p b with
  | nil => rfl
  | cons f u ih =>
    rw [padded,List.foldl_append,List.foldl_append,neutral,(block_spec f).2]
    exact ih _ _

theorem expose (p : Nat) (f : Command) (u : Script) :
    full p (f::u)=(idle (23*p)++block f)++padded (next p) u := by
  simp only [full,padded,show 23*p=p+22*p by omega,idlePlus,List.append_assoc]

end Rule30.Copper.Weft
