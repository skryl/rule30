import Rule30.Center

/-!
Along any lattice path moving by at most one cell per tick, two
adjacent readings determine an entire interval to the left. This
also compares two different times and a relative spatial offset.
-/

namespace Rule30.Transit.Drift
open Center (Edge)

def Walk (r : Nat → Int) := ∀ t, r t-1≤r (t+1) ∧ r (t+1)≤r t+1

def Equal (x y : Row) (p : Nat) (d : Int) (t : Nat) (i : Int) :=
  run x t i=run y (t+p) (i+d)

def Pair (x y : Row) (p : Nat) (d : Int) (t : Nat) (i : Int) :=
  Equal x y p d t i ∧ Equal x y p d t (i+1)

variable {r : Nat → Int} {x y : Row} {p : Nat} {d : Int} {s t n : Nat} {i : Int}

theorem previous (a : Equal x y p d t (i+1)) (b : Equal x y p d t (i+2))
    (c : Equal x y p d (t+1) (i+1)) : Equal x y p d t i := by
  unfold Equal at *
  rw [show t+1+p=t+p+1 by omega,run,run,step,step,localRule,localRule,
    show i+1-1=i by omega,show i+1+d-1=i+d by omega,show i+1+d+1=i+2+d by omega,
    show i+1+1=i+2 by omega,a,b,Bool.xor_left_inj] at c
  exact c

theorem back (a : Pair x y p d t i) {L : Int}
    (b : ∀ k, L≤k → k≤i → Equal x y p d (t+1) k) (m : Nat)
    (c : L-1≤i-m) : Equal x y p d t (i-m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases z : m=0
    · simpa [z] using a.1
    apply previous
    · rw [show i-m+1=i-↑(m-1:Nat) by omega]
      exact ih _ (by omega) (by omega)
    · by_cases v : m=1
      · rw [show i-m+2=i+1 by omega];exact a.2
      rw [show i-m+2=i-↑(m-2:Nat) by omega]
      exact ih _ (by omega) (by omega)
    exact b _ (by omega) (by omega)

theorem recover (path : Walk r)
    (agree : ∀ t, s≤t → t≤s+n → Pair x y p d t (r t))
    (lo : r (s+n)-n≤i) (hi : i≤r s+1) : Equal x y p d s i := by
  induction n generalizing s i with
  | zero =>
    rw [Nat.add_zero] at lo
    have a := agree s (by omega) (by omega)
    by_cases h : i=r s
    · rw [h];exact a.1
    rw [show i=r s+1 by omega];exact a.2
  | succ n ih =>
    have a := agree s (by omega) (by omega)
    by_cases z : i=r s+1
    · rw [z];exact a.2
    have b (k : Int) (l : r (s+(n+1))-n≤k) (u : k≤r s) :
        Equal x y p d (s+1) k := by
      refine ih (fun t f g => agree t (by omega) (by omega)) ?_ ?_
      · rwa [show s+1+n=s+(n+1) by omega]
      have := path s
      omega
    have g := back a b (r s-i).toNat (by omega)
    rwa [show r s-↑(r s-i).toNat=i by omega] at g

/-- A known disagreement at time s forces a mismatch by the first
time the backward cone of the pair covers its site. -/
theorem conflict (path : Walk r) (bad : ¬Equal x y p d s i)
    (lo : r (s+n)-n≤i) (hi : i≤r s+1) :
    ∃ t, s≤t ∧ t≤s+n ∧ ¬Pair x y p d t (r t) := by
  apply Classical.byContradiction
  intro h
  exact bad (recover path (fun t u v => Classical.byContradiction fun g =>
    h ⟨t,u,v,g⟩) lo hi)

theorem separated {a b : Int} (e : Edge x a) (f : Edge y b)
    (path : Walk r) (distinct : b-p-d<a)
    (lo : r (s+n)-n≤b-↑(s+p:Nat)-d) (hi : b-↑(s+p:Nat)-d≤r s+1) :
    ∃ t, s≤t ∧ t≤s+n ∧ ¬Pair x y p d t (r t) := by
  refine conflict path ?_ lo hi
  rw [Equal,(e.after s).2 _ (by omega),Int.sub_add_cancel,(f.after (s+p)).1]
  decide

end Rule30.Transit.Drift
