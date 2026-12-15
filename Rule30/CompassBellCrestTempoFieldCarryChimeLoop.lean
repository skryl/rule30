import Rule30.CompassBellCrestTempoFieldCarryChimeSecond

/-! Each cycle starts with a real test and ends with two returns.
On a high branch the first return writes both successors. On a
low branch the other return writes them. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)

def reps (a : Bool) : Nat → Word
  | 0 => []
  | n+1 => loop a++reps a n

theorem repsAdd (a : Bool) (m n : Nat) : reps a (m+n)=reps a m++reps a n := by
  induction m with
  | zero => simp [reps]
  | succ m ih => rw [Nat.succ_add,reps,reps,ih,List.append_assoc]

theorem repsLength (a : Bool) (m : Nat) : (reps a m).length=64*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [reps,List.length_append,ih,show (loop a).length=64 by rfl]
    omega

theorem consume (p : Nat) (u v : Word) :
    go (cfg p (u++v)) u.length=cfg (p+u.length) (v++batch p u) := by
  induction u generalizing p v with
  | nil => simp [go,iterateSource,batch]
  | cons b u ih =>
    rw [List.cons_append,List.length_cons,go,iterateSource,pop,List.append_assoc,
      ←go,ih,List.append_assoc,batch,show p+1+u.length=p+(u.length+1) by omega]

def test (a : Bool) (n : Nat) := cfg (Tag.phase a) (reps a (n+1))
def leave (a : Bool) (n : Nat) :=
  cfg (Tag.phase a+2) (secondPair a++(thirdPair (!a)++reps a n))
def back (a : Bool) (n : Nat) :=
  cfg (Tag.phase a+4) (thirdPair a++reps (!a) (n+(if a then 0 else 2)))

theorem testStep (a : Bool) (n : Nat) :
    go (test a n) 34=leave a n := by
  have h := consume (Tag.phase a) (major a) (secondPair a++(thirdPair (!a)++reps a n))
  rw [show batch (Tag.phase a) (major a)=[] by cases a <;> decide,List.append_nil] at h
  rw [test,reps,loop,List.append_assoc,List.append_assoc]
  cases a <;> exact h

theorem leaveStep (a : Bool) (n : Nat) :
    go (leave a n) 18=back (!a) n := by
  have h := consume (Tag.phase a+2) (secondPair a) (thirdPair (!a)++reps a n)
  rw [show batch (Tag.phase a+2) (secondPair a)=reps a (if a then 2 else 0) by
    cases a <;> decide,List.append_assoc,←repsAdd] at h
  cases a <;> exact h

theorem backStep (a : Bool) (n : Nat) :
    go (back a n) 12=test (!a) (n+1) := by
  let k := n+(if a then 0 else 2)
  have h := consume (Tag.phase a+4) (thirdPair a) (reps (!a) k)
  rw [show batch (Tag.phase a+4) (thirdPair a)=reps (!a) (if a then 2 else 0) by
    cases a <;> decide,←repsAdd,show k+(if a then 2 else 0)=n+1+1 by unfold k;split <;> omega] at h
  cases a <;> exact h

theorem round (a : Bool) (n : Nat) : go (test a n) 64=test a (n+1) := by
  rw [show (64:Nat)=34+18+12 by decide,plus,plus,testStep,leaveStep,backStep,Bool.not_not]

theorem count (a : Bool) (n : Nat) : go (test a 0) (64*n)=test a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,plus,ih,round]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
