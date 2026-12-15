import Rule30.TransitSpoolScratch
import Rule30.TransitSpoolSchedule

/-!
Prepare programs for all n-bit scripts together. The joint label
includes the inactive branch and the scratch table in every program.
At a contact the fresh phase can choose the active branch in each
program independently, without modifying that label.
-/
namespace Rule30.Transit.Spool
open Experiments (pack pack_lt pack_eq)

abbrev Family := Nat → Nat

def palette (k n : Nat) := (colors k)^(2^n)
def tag (k n m : Nat) (p : Family) (i : Nat) :=
  pack (colors k) (fun w => shade k m (p w) i) (2^n)
def rank (k n m : Nat) (p : Family) (i : Nat) :=
  count (tag k n m p) (tag k n m p i) i

/-- The parity of the requested commands through boundary j. -/
def total (w : Nat) : Nat → Bool
  | 0 => false
  | i+1 => total w i ^^ w.testBit i

def put (m p i : Nat) (b : Bool) :=
  if (op m p i).b=b then p else p+jump m i

def extend (k n m : Nat) (p : Family) (i : Nat) : Family := fun w =>
  put m (p w) i (total w (rank k n m p i))

def family (k n m : Nat) : Nat → Family
  | 0 => fun _ => 0
  | i+1 => extend k n m (family k n m i) i

variable {k n m i j u w p : Nat}

theorem bounded (k n m : Nat) (p : Family) (i : Nat) :
    tag k n m p i<palette k n :=
  pack_lt (fun _ => colorBound ..) _

theorem sameShade {v : Family} (e : tag k n m v i=tag k n m v j) (b : w<2^n) :
    shade k m (v w) i=shade k m (v w) j :=
  pack_eq (f:=fun x => shade k m (v x) i) (g:=fun x => shade k m (v x) j)
    (fun _ => colorBound ..) (fun _ => colorBound ..) e w b

theorem put.correct (h : i<m) (p : Nat) (b : Bool) : (op m (put m p i b) i).b=b := by
  unfold put
  split
  · assumption
  next ne =>
    rw [(vary h p).1]
    exact (show ∀ a b : Bool, a≠b → (!a)=b by decide) _ _ ne

theorem extend.tag (h : i<m) (l : j≤i) (k n : Nat) (v : Family) :
    Spool.tag k n m (extend k n m v i) j=Spool.tag k n m v j := by
  unfold Spool.tag
  congr 1
  funext w
  rw [extend,put]
  split
  · rfl
  exact stable h l _ _

theorem extend.rank (h : i<m) (l : j≤i) (k n : Nat) (v : Family) :
    Spool.rank k n m (extend k n m v i) j=Spool.rank k n m v j := by
  rw [Spool.rank,Spool.rank,extend.tag h l]
  exact count.same _ (fun u a => extend.tag h (by omega) ..)

theorem programmed (h : i≤m) (l : j<i) (k n w : Nat) :
    (op m (family k n m i w) j).b=total w (rank k n m (family k n m i) j) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [family,extend.rank h (by omega)]
    by_cases a : j=i
    · rw [a]
      exact put.correct h _ _
    have b := ih (by omega) (by omega)
    rw [extend,put]
    split
    · exact b
    rw [previous (by omega) h]
    exact b

end Rule30.Transit.Spool
