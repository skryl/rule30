import Rule30.CopperGuardCycle
import Rule30.CompassQueueMaskTrial

/-!
Two cyclic rules. Each data bit in the first scan is followed
by a zero. The final 01 supplies the last generated pair of zeros.
At the first command after the scan the generated head is the OR
of all the data, with an infinite productive branch on any high.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
open Pulse (Word)
open CTS (Program initial halted next)
open Siren (after add)

def prog : Program := ⟨2,by decide,fun i =>
  if i.val=0 then [true,true] else [false,false]⟩

def pad : Word → Word
  | [] => []
  | b::w => b::false::pad w

def twice : Word → Word
  | [] => []
  | b::w => b::b::twice w

def data (w : Word) := pad w++[false,true]
def output (w : Word) := twice (List.replicate (w.count true) true++[false])
def count (n : Nat) := 2*n+2

theorem padSize (w : Word) : (pad w).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [pad,List.length_cons,List.length_cons,ih,List.length_cons];omega

theorem size (w : Word) : (data w).length=count w.length := by
  rw [data,List.length_append,padSize];rfl

theorem pair (a b : Bool) (u : Word) :
    after (initial prog (a::b::u)) 2=
      initial prog (u++(if a then [true,true] else [])++(if b then [false,false] else [])) := by
  cases a <;> cases b <;> simp [after,iterateSource,initial,next,prog]

theorem many (m : Nat) :
    twice (List.replicate (m+1) true++[false])=
    true::true::twice (List.replicate m true++[false]) := by
  rw [List.replicate_succ,List.cons_append,twice]

theorem scan (w u : Word) :
    after (initial prog (data w++u)) (count w.length)=initial prog (u++output w) := by
  induction w generalizing u with
  | nil =>
    change after (initial prog (false::true::u)) 2=_
    rw [pair]
    simp [output,twice]
  | cons b w ih =>
    change after (initial prog (b::false::(data w++u))) _=_
    rw [List.length_cons,show count (w.length+1)=2+count w.length by unfold count;omega,
      add,pair,if_neg Bool.false_ne_true,List.append_nil,List.append_assoc,ih]
    cases b
    · simp [output]
    simp only [Bool.true_eq,if_true,output,List.count_cons_self,many,List.append_assoc]
    rfl

theorem generated (w : Word) :
    after (initial prog (data w)) (count w.length)=initial prog (output w) := by
  simpa using scan w []

theorem leading (w : Word) :
    ∃ u, output w=decide (true∈w)::u := by
  by_cases e : true∈w
  · obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (List.count_pos_iff.mpr e))
    rw [output,h,many,decide_eq_true e]
    exact ⟨_,rfl⟩
  rw [decide_eq_false e,output,List.count_eq_zero_of_not_mem e]
  exact ⟨[false],rfl⟩

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
