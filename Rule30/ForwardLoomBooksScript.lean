import Rule30.ForwardLoomBooksSplit

/-! Literal frame instructions. Each slot gets the same space for
all three symbols. Only an E changes the weight of later tests.
A D turns the moving bit and every other letter pads the footer. -/
namespace Rule30.ForwardLoom.Books
open SparseTag (Line Token)
open Weave (Script score value trials points update)
open Escort (guard)
open Scale (flips)
open Balance (signed)

def feed (m a : Nat) (b : Bool) (w : Script) :=
  List.replicate (4*a) (some b)++guard (2*(m-a)) w

def main (m a : Nat) : Line → Script
  | [] => []
  | some true::xs => feed m a true (main (2*m) a xs)
  | some false::xs => feed m a false (none::main (2*m) a xs)
  | none::xs => feed m m true (main (2*m) m xs)

def pad : Line → Script
  | [] => []
  | some false::xs => pad xs
  | _::xs => none::pad xs

def word (xs : Line) := some true::(main 2 1 xs++pad xs)

def total (m : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => m+total (2*m) i

def limit (n : Nat) := 2*total 2 n

theorem totalEq (m n : Nat) : total m n+m=m*2^n := by
  induction n generalizing m with
  | zero => simp [total]
  | succ n ih =>
    rw [total,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 2,←Nat.mul_assoc]
    have := ih (2*m)
    omega

theorem checking (m a : Nat) (b s : Bool) (w : Script) :
    score (feed m a b w) s=4*a*points (some b) s+(2*(m-a)+score w s) ∧
    value (feed m a b w) s=value w s := by
  rw [feed,Scale.repeat_one,(Escort.balance ..).1]
  refine ⟨rfl,?_⟩
  have e (r : Nat) : value (guard r w) s=value w s := by
    induction r with
    | zero => rfl
    | succ r ih => exact ih
  generalize 4*a=n
  induction n with
  | zero => exact e _
  | succ n h => rw [List.replicate_succ,List.cons_append,value,update,h]

theorem extent {m a : Nat} (l : a≤m) (b : Bool) (w : Script) :
    trials (feed m a b w)=4*m+trials w ∧ flips (feed m a b w)=flips w := by
  have e (n : Nat) : flips (guard n w)=flips w := by
    induction n with
    | zero => rfl
    | succ n h => exact h
  have h (n : Nat) (u : Script) :
      trials (List.replicate n (some b)++u)=n+trials u ∧
      flips (List.replicate n (some b)++u)=flips u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append,trials,flips,ih.1,ih.2]
      omega
  rw [feed,(h ..).1,(h ..).2,e,(Escort.balance _ true _).2]
  omega

end Rule30.ForwardLoom.Books
