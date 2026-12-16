import Rule30.CopperGuardAperture

/-! Soundness of the finite filters. Every genuine transition
survives the tests in both time directions. The row cap only
replaces a region by the unrestricted set. -/
namespace Rule30.Copper.GuardAperture
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1000000

def Fits (x : Nat) : Region → Prop
  | none => True
  | some l => x∈l

variable {l r : Region} {x y n t : Nat}

theorem keyBit (x : Nat) : (key x).testBit (x%8191)=true := by
  simp [key,Nat.testBit_shiftLeft]

theorem maskBit {s : List Nat} {i : Nat} (f : Nat → Nat)
    (h : x∈s) (e : (f x).testBit i=true) : (mask f s).testBit i=true := by
  induction s with
  | nil => cases h
  | cons a s ih =>
    rw [mask,Nat.testBit_or]
    rcases List.mem_cons.mp h with rfl | v
    · rw [e,Bool.true_or]
    rw [ih v,Bool.or_true]

theorem chosen {s : List Nat} (f : Nat → Bool) (h : x∈s) (e : f x=true) :
    x∈select f s := by
  induction s with
  | nil => cases h
  | cons a s ih =>
    rw [select]
    rcases List.mem_cons.mp h with rfl | v
    · simp [e]
    cases f a <;> simp [ih v]

theorem copies {s : List Nat} (h : x∈s) (e : y=x ∨ y=x+2^n) :
    y∈duplicate (2^n) s := by
  induction s with
  | nil => cases h
  | cons a s ih =>
    rw [duplicate]
    rcases List.mem_cons.mp h with rfl | v
    · rcases e with rfl | rfl <;> simp
    simp [ih v]

theorem widen (h : Fits x l) (e : y=x ∨ y=x+2^n)
    (v : n<8 → t%11=0 → y=8%2^(n+1)) : Fits y (more n t l) := by
  cases l with
  | none => trivial
  | some s =>
    rw [more,Fits]
    cases a : (decide (n<8) && decide (t%11=0))
    · exact copies h e
    simp only [Bool.and_eq_true,decide_eq_true_eq] at a
    simpa using v a.1 a.2

theorem leftSafe (h : Fits x l) (g : Fits y r)
    (s : (swept n t x).testBit (y%8191)=true) : Fits y (left n t l r) := by
  cases l with
  | none => exact g
  | some p =>
    cases r with
    | none => exact g
    | some q =>
      exact chosen _ (show y∈q from g) (maskBit (swept n t) (show x∈p from h) s)

theorem rightSafe (h : Fits x l) (g : Fits y r)
    (s : (swept n t x).testBit (y%8191)=true) : Fits x (right n t l r) := by
  cases r with
  | none => cases l <;> exact h
  | some p =>
    cases l with
    | none => exact h
    | some q =>
      rw [right,Fits]
      apply chosen _ (show x∈q from h)
      rw [bne_iff_ne]
      intro e
      have v := congrArg (fun z : Nat => z.testBit (y%8191)) e
      have k := maskBit key (show y∈p from g) (keyBit y)
      simp [Nat.testBit_and,s,k] at v

theorem forget (h : Fits x l) : Fits x (trim l) := by
  cases l with
  | none => exact h
  | some s =>
    rw [trim]
    split
    · exact h
    trivial

end Rule30.Copper.GuardAperture
