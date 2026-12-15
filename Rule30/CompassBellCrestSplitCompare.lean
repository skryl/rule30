import Rule30.CompassBellCrestSplitPair

/-!
The binary projection tests a strict order without a sign
query. Each pass keeps the order and halves both counts. After
the prescribed number of passes the first count is zero and
the second count equals the comparison bit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
open Pulse (Word)

def reduced (m n : Nat) := (n+1-m%2)/2

theorem down (p : Bool) (n : Nat) :
    half p (List.replicate n false)=List.replicate ((n+1-p.toNat)/2) false := by
  induction n generalizing p with
  | zero => cases p <;> rfl
  | succ n ih =>
    rw [List.replicate_succ,half,ih]
    cases p
    · rw [if_pos rfl,show (n+1+1-Bool.toNat false)/2=(n+1-Bool.toNat (!false))/2+1
        by simp;omega,List.replicate_succ]
    rw [if_neg (by decide),show (n+1+1-Bool.toNat true)/2=(n+1-Bool.toNat (!true))/2
      by simp]

theorem middleStep (m n : Nat) :
    half false (Rise.pair m n)=Rise.pair (m/2) (reduced m n) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => exact down false n
    | 1 =>
      rw [Rise.pair,List.replicate_succ,List.cons_append,half,if_neg (by decide)]
      exact down true n
    | m+2 =>
      change half false (true::true::Rise.pair m n)=_
      rw [half,if_neg (by decide),half,Bool.not_false,Bool.not_true,if_pos rfl,ih m (by omega),
        show (m+2)/2=m/2+1 by omega,
        show reduced (m+2) n=reduced m n by unfold reduced;omega,
        Rise.pair,Rise.pair,List.replicate_succ,List.cons_append]

theorem smaller (m n : Nat) : m/2<reduced m n ↔ m<n := by
  unfold reduced
  omega

def walk : Nat → Word → Word
  | 0,u => u
  | d+1,u => walk d (half false u)

theorem projected (h m n : Nat) (l : m<2^h) (r : n≤2^h) :
    walk h (Rise.pair m n)=if m<n then [false] else [] := by
  induction h generalizing m n with
  | zero =>
    rw [show m=0 by omega]
    rcases show n=0 ∨ n=1 by omega with z|z <;> rw [z] <;> decide
  | succ h ih =>
    rw [Nat.pow_succ] at l r
    rw [walk,middleStep,ih _ _ (by omega) (by unfold reduced;omega)]
    simp only [smaller]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
