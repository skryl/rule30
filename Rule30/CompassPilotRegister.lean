import Rule30.CompassPilotReach

/-!
A left-to-right finite register. For every possible final phase
and increment through the generated tape it records whether a one
already forces a mark in one of the three passes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pilot
open Pulse (Word)

structure Register where
  phase : P
  offset : P
  bad : P → P → Bool

def danger (u : List P) (r m : P) :=
  (2:P)∈u ∨ (2:P)∈rotate r u ∨ (2:P)∈rotate (r+m) (rotate r u)

instance (u : List P) (r m : P) : Decidable (danger u r m) := by
  unfold danger;infer_instance

def record (z : Summary) : Register :=
  ⟨z.1,times z.2.length,fun r m => decide (danger z.2 r m)⟩

def save (w : Word) := record (describe 0 w)

def signal (q s r m : P) :=
  decide (q=2 ∨ r+s+q=2 ∨ r+m+s+(r+s+q)=2)

def update (x : Register) (b : Bool) : Register where
  phase := inc x.phase
  offset := if b then add2 x.offset else x.offset
  bad r m := x.bad r m || (b && signal x.phase x.offset r m)

def answer (x : Register) := x.bad x.phase x.offset

theorem final (w : Word) : answer (save w)=true ↔ marked w := by
  rw [pilotMark,answer,save,record]
  simp only [decide_eq_true_eq,danger,accepts,detects,go,jump]

theorem tailPhase (q : P) (w : Word) (b : Bool) :
    finish q (w++[b])=inc (finish q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons h w ih => exact ih _

theorem tailTag (q : P) (w : Word) (b : Bool) :
    tags q (w++[b])=tags q w++(if b then [finish q w] else []) := by
  induction w generalizing q with
  | nil => cases b <;> rfl
  | cons h w ih => cases h <;> simp [tags,finish,ih]

theorem last (u : List P) (q r : P) :
    rotate r (u++[q])=rotate r u++[jump r u.length+q] := by
  induction u generalizing r with
  | nil => rw [List.length_nil,zero];rfl
  | cons p u ih =>
    rw [List.cons_append,rotate,rotate,List.cons_append,ih,List.length_cons,following]

theorem growing (u : List P) (q r m : P) :
    danger (u++[q]) r m ↔ danger u r m ∨ signal q (times u.length) r m=true := by
  simp only [danger,last,size,jump,signal,decide_eq_true_eq,List.mem_append,
    List.mem_singleton]
  rw [eq_comm (a:=(2:P)) (b:=q),eq_comm (a:=(2:P)) (b:=r+times u.length+q),
    eq_comm (a:=(2:P)) (b:=r+m+times u.length+(r+times u.length+q))]
  simp only [or_assoc,or_comm,or_left_comm]

theorem increment (n : Nat) : times (n+1)=add2 (times n) := by
  apply Fin.ext
  change (2*(n+1))%3=(((2*n)%3+1)%3+1)%3
  omega

theorem pushed (w : Word) (b : Bool) : save (w++[b])=update (save w) b := by
  cases b with
  | false =>
    simp [save,record,describe,tailPhase,tailTag,update]
  | true =>
    simp only [save,record,describe,tailPhase,tailTag,if_true,List.length_append,
      List.length_cons,List.length_nil,Nat.zero_add,increment,update,Bool.true_and]
    congr 1
    funext r m
    rw [Bool.eq_iff_iff,decide_eq_true_eq,growing,Bool.or_eq_true,decide_eq_true_eq]

theorem sequence (w : Word) : w.foldl update (save [])=save w := by
  suffices ∀ (w v : Word), v.foldl update (save w)=save (w++v) by
    simpa using this [] w
  intro u v
  induction v generalizing u with
  | nil => simp
  | cons b v ih => rw [List.foldl_cons,←pushed,ih,List.append_assoc,List.singleton_append]

end Rule30.Rotor.Front.Pair.Compass.Pilot
