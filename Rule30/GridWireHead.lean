import Rule30.GridWireStart

/-!
A fixed site's previous result always feeds another result there
within two ticks. The eastern neighbor selects the delay. A change
of just the result bit also reverses the following tick's selector.
All identities are on unedited runs except the explicitly labeled
one-cell sensitivity tests.
-/
namespace Rule30.Grid.Wire.Head
open DelayWord (replace)

def lag (x : Row) (i : Int) : Nat := if x (i+1) then 2 else 1
def operand (x : Row) (i : Int) : Bool :=
  if x (i+1) then x (i-2) ^^ !x (i-1) else x (i-1)

theorem bounds (x : Row) (i : Int) : 1≤lag x i ∧ lag x i≤2 := by
  unfold lag
  split <;> decide

theorem pair (x : Row) (i : Int) :
    run x 2 i=(x (i-2) ^^ ((x (i+1) || x (i+2)) && !(x (i-1) ^^ x i))) := by
  have f : ∀ a b c d e,
      localRule (localRule a b c) (localRule b c d) (localRule c d e)=
        (a ^^ ((d || e) && !(b ^^ c))) := by decide
  simp only [run,step,Int.sub_add_cancel,Int.add_sub_cancel,
    show i-1-1=i-2 by omega,show i+1+1=i+2 by omega,f]

theorem write (x : Row) (i : Int) :
    run x (lag x i) i=(x i ^^ operand x i) := by
  cases e : x (i+1) with
  | false =>
    rw [lag,operand,e,if_neg (by decide),if_neg (by decide)]
    change localRule (x (i-1)) (x i) (x (i+1))=_
    rw [localRule,e,Bool.or_false,Bool.xor_comm]
  | true =>
    rw [lag,operand,e,if_pos rfl,if_pos rfl,pair,e,Bool.true_or,Bool.true_and]
    exact (show ∀ a b c : Bool,(a ^^ !(b ^^ c))=(c ^^ (a ^^ !b)) by decide) _ _ _

theorem execute (x : Row) (i : Int) (t : Nat) :
    run x (t+lag (run x t) i) i=(run x t i ^^ operand (run x t) i) := by
  rw [run_add,write]

theorem select (x : Row) (i : Int) (t : Nat) :
    run x (t+1) (i+1)=(run x t i ^^ (run x t (i+1) || run x t (i+2))) := by
  rw [run,step,localRule,Int.add_sub_cancel,show i+1+1=i+2 by omega]

/-- Replacing just a generated bit changes the selected future bit.
This test leaves the current selector and operand untouched. -/
theorem replace_result (x : Row) (i : Int) (b : Bool) :
    run (replace x i b) (lag x i) i=(b ^^ operand x i) := by
  have h : lag (replace x i b) i=lag x i := by
    simp (disch := omega) only [lag,replace,if_neg]
  rw [←h,write]
  simp (disch := omega) only [operand,replace,if_neg,ite_true]

/-- The same one-bit change switches the next instruction at the
same site, whatever values the other cells have. -/
theorem replace_choice (x : Row) (i : Int) :
    lag (step (replace x i (!x i))) i=3-lag (step x) i := by
  have f : ∀ a b : Bool,
      (if (!a ^^ b) then (2 : Nat) else 1) = 3-(if (a ^^ b) then 2 else 1) := by decide
  simp (disch := omega) only [lag,step,replace,localRule,Int.add_sub_cancel,
    if_neg,ite_true,f]

theorem used (x : Row) (i : Int) (t : Nat) :
    let y := run x t
    let z := replace y i (!y i)
    run z (lag y i) i= !run x (t+lag y i) i ∧
      lag (step z) i=3-lag (run x (t+1)) i := by
  dsimp only
  rw [replace_result,execute,replace_choice]
  exact ⟨(show ∀ a b : Bool,(!a ^^ b)= !(a ^^ b) by decide) _ _,rfl⟩

/-- A dependency chain extracted from the run. The read/modify
identity holds at every tick, including ticks outside this chain. -/
def time (x : Row) (i : Int) (s : Nat) : Nat → Nat
  | 0 => s
  | k+1 => let t := time x i s k; t+lag (run x t) i

theorem speed (x : Row) (i : Int) (s k : Nat) :
    s+k≤time x i s k ∧ time x i s k≤s+2*k := by
  induction k with
  | zero => simp [time]
  | succ k ih =>
    have := bounds (run x (time x i s k)) i
    rw [time]
    omega

theorem chain (x : Row) (i : Int) (s k : Nat) :
    let t := time x i s k
    let y := run x t
    run x (time x i s (k+1)) i=(y i ^^ operand y i) ∧
      run (replace y i (!y i)) (lag y i) i= !run x (time x i s (k+1)) i :=
  ⟨execute x i _,(used x i _).1⟩

end Rule30.Grid.Wire.Head
