import Rule30.HiddenTileIvyColumn

/-! Cyclic tables with unbounded peak queue size. There are
n double appends, n+1 erasures, then a final double append. -/
namespace Rule30.HiddenTile.Ivy.Count.Peak
open Fifo (table line)
open Twig (state)

def program (n : Nat) : CTS.Program where
  size := 2*n+2
  positive := by omega
  rules i := if i.val<n ∨ i.val=2*n+1 then [true,true] else []

def phase (n k : Nat) := k%(2*n+2)
def height (n k : Nat) :=
  if phase n k≤n then phase n k+1 else 2*n+1-phase n k

variable {n k : Nat}

theorem start (n : Nat) : phase n 0=0 := Nat.zero_mod _

theorem bound (n k : Nat) : phase n k<2*n+2 := Nat.mod_lt _ (by omega)

theorem forward (a : phase n k<2*n+1) : phase n (k+1)=phase n k+1 := by
  change (k+1)%(2*n+2)=_
  rw [←Nat.mod_add_mod k (2*n+2) 1]
  exact Nat.mod_eq_of_lt (show phase n k+1<2*n+2 by omega)

theorem wrap (a : phase n k=2*n+1) : phase n (k+1)=0 := by
  have d := (Nat.mod_add_mod k (2*n+2) 1).symm
  change phase n (k+1)=(phase n k+1)%(2*n+2) at d
  rw [a,Nat.mod_self] at d
  exact d

theorem rule (n k : Nat) : table (program n) k=
    if phase n k<n ∨ phase n k=2*n+1 then [true,true] else [] := rfl

theorem double (n k : Nat) : table (program n) k=[true,true] ↔
    phase n k<n ∨ phase n k=2*n+1 := by
  rw [rule]
  split <;> simp [*]

theorem erase (n k : Nat) : table (program n) k=[] ↔
    n≤phase n k ∧ phase n k<2*n+1 := by
  rw [rule]
  have e := bound n k
  split <;> simp <;> omega

theorem zero (n k : Nat) : height n k=0 ↔ phase n k=2*n+1 := by
  have e := bound n k
  unfold height
  split <;> omega

theorem profile (n : Nat) : Profile (program n) (height n) := by
  refine ⟨by rw [height,start,if_pos (by omega)],?_,?_⟩
  · intro k
    rw [double,erase]
    have u := bound n k
    by_cases a : phase n k=2*n+1
    · rw [height,height,wrap a,a]
      left
      rw [if_pos (by omega),if_neg (by omega)]
      omega
    rw [height,height,forward (by omega)]
    split <;> split <;> omega
  intro k
  rw [cut,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,erase,double,zero]
  have e := bound n k
  by_cases a : phase n k=2*n+1
  · rw [wrap a];omega
  rw [forward (by omega)]
  omega

theorem peak (n : Nat) : height n n=n+1 := by
  have e : phase n n=n := Nat.mod_eq_of_lt (by omega)
  rw [height,e,if_pos (by omega)]

end Rule30.HiddenTile.Ivy.Count.Peak
