import Rule30.TwoReachLocalGrid

/-!
A segment computes either equality with a proposed endpoint or the HALT
test directly. Splitting it only requires guessing the midpoint, even at
the root. A valid source state forces that guess uniquely.
-/
namespace Rule30.Two.Reach.Local
open Paths (Atom Place read)
open Pulse.Five (Formula)
open Ray (Label Table State)

variable {m n k x y : Nat} {a b : Place m} {s : State m}

def base (n : Nat) (a : Place m) : Option (Place m) → Formula (Atom m)
  | none => if n=0 then .atom (.terminal a.pc) else haltNext a
  | some z => short n a z

def go : Nat → Nat → Place m → Option (Place m) → Formula (Atom m)
  | 0,n,a,z => base n a z
  | k+1,n,a,z =>
    if n≤1 then base n a z else
      someTrue (midpoints a (n/2) (n-n/2) z) fun b =>
        .both (go k (n/2) a (some b)) (go k (n-n/2) b z)

private theorem base_eval (p : Table m) (u : Paths.Realizes a s x y) (l : n≤1) :
    ∃ b, Paths.Realizes b (iterateSource (step p) s n) x y ∧ distance a b≤n ∧
      ∀ z, Formula.eval (read p x y) (base n a z)=true ↔ selected p b z := by
  rcases show n=0 ∨ n=1 by omega with rfl|rfl
  · refine ⟨a,u,by simp [distance],?_⟩
    intro z
    cases z with
    | none => simp [base,Formula.eval,Paths.read,selected]
    | some z =>
      by_cases e : a=z
      · subst z; simp [base,short,Formula.eval,selected]
      simp [base,short,Formula.eval,selected,e,Ne.symm e]
  refine ⟨_,u.after p,one a _,?_⟩
  intro z
  cases z with
  | none => exact haltNext_eval p u
  | some z =>
    rw [base,short,if_neg (by decide),adjacent_eval p u,selected]
    exact eq_comm

private theorem split_run (p : Table m) (s : State m) (i j : Nat) :
    iterateSource (step p) s (i+j)=
      iterateSource (step p) (iterateSource (step p) s i) j := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih => rw [Nat.succ_add,iterateSource,ih];rfl

theorem endpoint (p : Table m) (u : Paths.Realizes a s x y) (l : n≤2^k) :
    ∃ b, Paths.Realizes b (iterateSource (step p) s n) x y ∧ distance a b≤n ∧
      ∀ z, Formula.eval (read p x y) (go k n a z)=true ↔ selected p b z := by
  induction k generalizing n s a with
  | zero => exact base_eval p u l
  | succ k ih =>
    by_cases e : n≤1
    · simp only [go,if_pos e]
      exact base_eval p u e
    rw [Nat.pow_succ] at l
    obtain ⟨c,rc,dc,fc⟩ := ih u (n:=n/2) (by omega)
    obtain ⟨b,rb,db,fb⟩ := ih rc (n:=n-n/2) (by omega)
    have eqn : n/2+(n-n/2)=n := by omega
    rw [← split_run,eqn] at rb
    have v := triangle dc db
    rw [eqn] at v
    refine ⟨b,rb,v,?_⟩
    intro z
    rw [go,if_neg e,some_eval]
    constructor
    · rintro ⟨w,_,g⟩
      rw [Formula.eval,Bool.and_eq_true,fc,selected] at g
      rw [g.1] at g
      exact (fb z).mp g.2
    intro g
    have f : fits c (n-n/2) z=true := by
      cases z with
      | none => rfl
      | some z =>
        rw [selected] at g
        rw [fits,g,decide_eq_true_eq]
        exact db
    exact ⟨c,member dc f,by rw [Formula.eval,Bool.and_eq_true,fc,selected,fb];exact ⟨rfl,g⟩⟩

def rounds (h : Nat) := if h≤1 then 0 else (h-1).log2+1

theorem cover (h : Nat) : h≤2^rounds h := by
  rw [rounds]
  split
  · simp_all
  have g : h-1<2^((h-1).log2+1) := Nat.lt_log2_self
  omega

def formula (q : Label m) (h : Nat) :=
  trim (go (rounds h) h (Paths.beginAt q) none)

theorem correct (p : Table m) (s : State m) (h : Nat) :
    Formula.eval (Paths.read p s.x s.y) (formula s.pc h)=true ↔
      ∃ t, t≤h ∧ stopped p (iterateSource (step p) s t) := by
  have u : Paths.Realizes (Paths.beginAt s.pc) s s.x s.y := by
    simp [Paths.Realizes,Paths.beginAt]
  obtain ⟨b,r,_,f⟩ := endpoint p u (cover h)
  rw [formula,(trim_spec _ _).1,f,selected,← Paths.by_horizon,stopped,← r.1]

end Rule30.Two.Reach.Local
