import Rule30.DoubleRelayBobbinWeaveCounterPath

/-! One bank contains arbitrary interleaved X cells, Y cells and inert positions. Exactly 2^x and 2^y positions are active. A parity scan retains every other selected cell and turns discarded cells inert. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Twin
open Weave.Counter (Program Move Path Safe)
set_option Elab.async false

/-- A live X, a live Y or an inert cell. -/
abbrev Token := Option Bool
abbrev Bank := List Token

def hit (d : Bool) (a : Token) := decide (a=some d)
def size (d : Bool) (u : Bank) := (u.filter (hit d)).length
def odd (n : Nat) := decide (n%2=1)

def duplicate (d : Bool) (a : Token) := if hit d a then [a,a] else [a]

def twice (d : Bool) (u : Bank) := u.flatMap (duplicate d)

def sift (d q : Bool) (a : Token) := if hit d a && !q then none else a

def halve (d : Bool) (q : Bool) : Bank → Bank
  | [] => []
  | a::u => let t := q ^^ hit d a
            sift d t a :: halve d t u

def finish (d zero : Bool) (u : Bank) := if zero then some d :: u else u

def finishBit (d q : Bool) : Bank → Bool
  | [] => q
  | a::u => finishBit d (q ^^ hit d a) u

theorem size_cons (d : Bool) (a : Token) (u : Bank) :
    size d (a::u)=size d u+(if hit d a then 1 else 0) := by
  rw [size,List.filter_cons,size]
  cases hit d a <;> simp

theorem size_append (d : Bool) (u v : Bank) : size d (u++v)=size d u+size d v := by
  rw [size,List.filter_append,List.length_append]
  rfl

theorem size_repeat (d x : Bool) (n : Nat) :
    size d (List.replicate n (some x))=if x=d then n else 0 := by
  induction n with
  | zero => simp [size]
  | succ n ih =>
    rw [List.replicate_succ,size_cons,ih]
    by_cases h : x=d <;> simp [hit,h]

theorem size_twice (d x : Bool) (u : Bank) :
    size x (twice d u)=if x=d then 2*size x u else size x u := by
  induction u with
  | nil => simp [size,twice]
  | cons a u ih =>
    rw [twice,List.flatMap_cons,←twice,size_append,ih,size_cons]
    cases a with
    | none => simp [duplicate,hit,size]
    | some v =>
      cases d <;> cases x <;> cases v <;>
        simp [duplicate,hit,size] <;> omega

theorem parity (d q : Bool) (u : Bank) : finishBit d q u=(q ^^ odd (size d u)) := by
  induction u generalizing q with
  | nil => cases q <;> rfl
  | cons a u ih =>
    rw [finishBit,ih,size_cons]
    have h (n : Nat) : odd (n+1)=(!(odd n)) := by
      apply Bool.eq_iff_iff.mpr
      simp [odd]
      omega
    cases hit d a <;> simp [h]

theorem size_halve (d x q : Bool) (u : Bank) :
    size x (halve d q u)=
      if x=d then (size x u+(if q then 0 else 1))/2 else size x u := by
  induction u generalizing q with
  | nil => cases q <;> simp [size,halve]
  | cons a u ih =>
    rw [halve,size_cons,ih,size_cons]
    cases a with
    | none => simp [hit,sift]
    | some v =>
      cases d <;> cases x <;> cases v <;> cases q <;> simp [sift,hit] <;> omega

theorem size_finish (d x b : Bool) (u : Bank) :
    size x (finish d b u)=size x u+(if x=d ∧ b=true then 1 else 0) := by
  cases b <;> simp [finish,size_cons,hit,eq_comm]

theorem parityPower (n : Nat) : odd (2^n)=decide (n=0) := by
  cases n with
  | zero => rfl
  | succ n => simp [odd,Nat.pow_succ]

theorem firstPower (n : Nat) : (2^n+1)/2=2^(n-1) := by
  cases n with
  | zero => rfl
  | succ n => rw [Nat.pow_succ,Nat.succ_sub_one];omega

theorem secondPower (n : Nat) :
    (2^n+(if decide (n=0) then 0 else 1))/2+(if n=0 then 1 else 0)=2^(n-1) := by
  cases n with
  | zero => rfl
  | succ n => simp only [Nat.succ_ne_zero,decide_false,if_false,reduceCtorEq,
      Nat.succ_sub_one,Nat.pow_succ];omega

end Rule30.DoubleRelay.Bobbin.Track.Twin
