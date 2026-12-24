import Rule30.CouplerStripeSelectBankVoteEastRulerResult

/-! Matching code prefixes have the same length at
all phases and after advancing by any common number of blocks.
Every digit is transmitted with a sign fixed by lower digits. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {f g : Nat → Nat → Bool} {m n d k : Nat}

theorem agreement (a : Changes f) (m : Nat) (e : d=2^k*(2*n+1)) (i : Nat) (l : i<k) :
    f (m+d) i=f m i := by
  rw [e]
  exact a.many _ _ l

theorem opposite (a : Changes f) (m : Nat) (e : d=2^k*(2*n+1)) :
    f (m+d) k=(!f m k) := by
  rw [e,a.odd]

def Preserves (f g : Nat → Nat → Bool) :=
  ∀m t n : Nat,AtWord f m n (f t) ↔ AtWord g m n (g t)

theorem follows (a : Changes f) (b : Changes g) {t : Nat} (e : AtWord f m n (f t))
    (z : m≤t) : AtWord g m n (g t) := by
  by_cases c : m=t
  · rw [c]
    exact fun _ _ => rfl
  obtain ⟨k,u,v⟩ := factor (t-m) (by omega)
  have r : t=m+(t-m) := by omega
  have l : n≤k := by
    by_cases h : k<n
    · have d := opposite a m v
      rw [←r,←e k h] at d
      exact False.elim ((show ∀b : Bool,b≠(!b) by decide) _ d)
    omega
  intro i u
  have w := agreement b m v i (by omega)
  rw [←r] at w
  exact w.symm

theorem transfer (a : Changes f) (b : Changes g) {t : Nat}
    (e : AtWord f m n (f t)) : AtWord g m n (g t) := by
  rcases Nat.le_total m t with l|l
  · exact follows a b e l
  have d : AtWord f t n (f m) := fun i y => (e i y).symm
  exact fun i y => (follows a b d l i y).symm

theorem preserves (a : Changes f) (b : Changes g) :
    Preserves f g :=
  fun _ _ _ => ⟨transfer a b,transfer b a⟩

def advance (g : Nat → Nat → Bool) (u m i : Nat) := g (m+u) i

theorem forward (b : Changes g) (u : Nat) : Changes (advance g u) := by
  intro m i
  rw [advance,advance,Nat.add_right_comm,b]

theorem sign (a : Changes f) (b : Changes g) {t : Nat} (e : AtWord f m n (f t)) :
    (f m n ^^ g m n)=(f t n ^^ g t n) := by
  have u : f m n=f t n ↔ g m n=g t n := by
    have z := preserves a b m t (n+1)
    have v := transfer a b e
    constructor
    · intro h
      exact z.mp (fun i l => by
        by_cases y : i=n
        · rwa [y]
        exact e i (by omega)) n (Nat.lt_succ_self _)
    intro h
    exact z.mpr (fun i l => by
      by_cases y : i=n
      · rwa [y]
      exact v i (by omega)) n (Nat.lt_succ_self _)
  exact (show ∀a b c d : Bool,(a=c ↔ b=d) → (a ^^ b)=(c ^^ d) by decide) _ _ _ _ u

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
