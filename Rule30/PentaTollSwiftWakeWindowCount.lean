import Rule30.PentaTollSwiftWakeWindow

/-!
Each sufficiently long window has a raw prefix of exact period 2^n
in the window number. Every n-digit state occurs in every block of
2^n consecutive windows. There is no precision bound in the path.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Window
open Transit.Front
set_option Elab.async false

variable {x : Row} {r : Nat → Int}

theorem appears (h : Rays x 1 r) (a : r 6=4) (lower n : Nat) (w : Nat → Bool) :
    ∃ m, lower≤m ∧ m<lower+2^n ∧ ∀ i,i<n → raw x m (offset r i)=w i := by
  induction n with
  | zero => exact ⟨lower,by omega,by simp,fun i l => by omega⟩
  | succ n ih =>
    obtain ⟨m,l,u,g⟩ := ih
    by_cases z : raw x m (offset r n)=w n
    · refine ⟨m,l,by rw [Nat.pow_succ];omega,?_⟩
      intro i v
      by_cases e : i=n
      · subst i;exact z
      exact g i (by omega)
    refine ⟨m+2^n,by omega,by rw [Nat.pow_succ];omega,?_⟩
    intro i v
    by_cases e : i=n
    · subst i
      rw [flip h a]
      exact (show ∀ b c : Bool,b≠c → (!b)=c by decide) _ _ z
    exact (intact h a m n (later h a (by omega))).trans (g i (by omega))

theorem distinct (h : Rays x 1 r) (a : r 6=4) (n m : Nat)
    {d : Nat} (p : 0<d) (l : d<2^n) :
    ∃ i,i<n ∧ raw x (m+d) (offset r i)≠raw x m (offset r i) := by
  induction n generalizing d with
  | zero => rw [Nat.pow_zero] at l;omega
  | succ n ih =>
    rw [Nat.pow_succ] at l
    rcases Nat.lt_trichotomy d (2^n) with e|e|e
    · obtain ⟨i,b,g⟩ := ih p e
      exact ⟨i,by omega,g⟩
    · subst d
      exact ⟨n,by omega,by rw [flip h a];simp⟩
    obtain ⟨i,b,g⟩ := ih (d:=d-2^n) (by omega) (by omega)
    refine ⟨i,by omega,?_⟩
    rw [show m+d=m+(d-2^n)+2^n by omega,intact h a _ n (later h a b)]
    exact g

/-- The first difference after a 2^n-window delay is itself a raw
bit of the stream. No decoder or gate selection drives the count. -/
theorem firstDifference (h : Rays x 1 r) (a : r 6=4) (m n : Nat) :
    (∀ j,j<offset r n → raw x (m+2^n) j=raw x m j) ∧
      raw x (m+2^n) (offset r n)≠raw x m (offset r n) := by
  refine ⟨fun _ l => intact h a m n l,?_⟩
  rw [flip h a]
  simp

theorem precision (h : Rays x 1 r) (a : r 6=4) (n : Nat) :
    ∀ m, offset r n≤m →
      (∀ i,i<n → offset r i<width m) ∧
      (∀ j,j<offset r n → raw x (m+2^n) j=raw x m j) ∧
      (∀ d,0<d → d<2^n → ∃ j,j<offset r n ∧ raw x (m+d) j≠raw x m j) := by
  intro m l
  refine ⟨?_,fun _ v => intact h a m n v,?_⟩
  · intro i u
    have := later h a u
    unfold width
    omega
  intro d p u
  obtain ⟨i,z,f⟩ := distinct h a n m p u
  exact ⟨_,later h a z,f⟩

/-- A fixed unfiltered prefix long enough to contain the n digits
distinguishes all 2^n states. The chosen length need not be minimal. -/
theorem uniform (h : Rays x 1 r) (a : r 6=4) (n m bound : Nat)
    (l : offset r n≤bound) (u : bound≤m) :
    (∀ j,j<bound → date m j≤elapsed (m+1)) ∧
    (∀ d,0<d → d<2^n → ∃ j,j<bound ∧ raw x (m+d) j≠raw x m j) ∧
    (∀ w : Nat → Bool,∃ k,m≤k ∧ k<m+2^n ∧
      ∀ i,i<n → offset r i<bound ∧ raw x k (offset r i)=w i) := by
  refine ⟨?_,?_,?_⟩
  · intro j b
    rw [date,step]
    unfold width
    omega
  · intro d p v
    obtain ⟨i,z,f⟩ := distinct h a n m p v
    exact ⟨_,Nat.lt_of_lt_of_le (later h a z) l,f⟩
  intro w
  obtain ⟨k,q,b,f⟩ := appears h a m n w
  exact ⟨k,q,b,fun i g => ⟨Nat.lt_of_lt_of_le (later h a g) l,f i g⟩⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Window
