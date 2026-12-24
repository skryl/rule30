import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBoundary

/-! The first varying site in two delayed views of a single orbit.
The search is a mathematical locator, with an explicit finite bound. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Wake
open Carrier (ray Agree)

structure Front (a b : Row) (i : Int) : Prop where
  prior : ∀k,k<i → a k=b k
  different : a i≠b i

def seek (a b : Row) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let j := seek a b n
    if a j=b j then n+1 else j

private theorem first (a b : Row) (n : Nat) :
    seek a b n≤n ∧ (∀k : Nat,k<seek a b n → a k=b k) ∧
      (a (seek a b n)=b (seek a b n) → seek a b n=n) := by
  induction n with
  | zero => simp [seek]
  | succ n ih =>
    obtain ⟨l,p,f⟩ := ih
    rw [seek]
    split
    next e =>
      specialize f e
      refine ⟨Nat.le_refl _,?_,fun _ => rfl⟩
      intro k h
      by_cases m : k=n
      · rw [m,←f]
        exact e
      exact p k (by omega)
    next e => exact ⟨by omega,p,fun g => False.elim (e g)⟩

private theorem frontAt {a b : Row} {n : Nat} (z : Agree 0 a b) (h : ¬Agree (↑n) a b) :
    Front a b (seek a b n) := by
  obtain ⟨l,g,e⟩ := first a b n
  have u (k : Int) (m : k<↑(seek a b n)) : a k=b k := by
    by_cases q : k≤0
    · exact z _ q
    simpa only [show (↑k.toNat:Int)=k by omega] using g k.toNat (by omega)
  refine ⟨u,fun f => h ?_⟩
  intro j hj
  by_cases w : j=↑(seek a b n)
  · rw [w]
    exact f
  specialize e f
  exact u j (by omega)

def edge (x : Row) (p t : Nat) : Int :=
  seek (ray x t) (ray (view x p) t) (2*(t/5)+2+cap p)

variable {x : Row} {q : Bool} {p : Nat}

theorem front (h : valid x [] q) (pos : 0<p) (t : Nat) :
    Front (ray x t) (ray (view x p) t) (edge x p t) := by
  apply frontAt (fun i g => inside h p t i (by omega))
  rw [show (↑(2*(t/5)+2+cap p:Nat):Int)=2*↑(t/5:Nat)+2+↑(cap p) by omega]
  exact outside h pos t

theorem range (h : valid x [] q) (pos : 0<p) (t : Nat) :
    2*↑(t/5:Nat)<edge x p t ∧ edge x p t≤2*↑(t/5:Nat)+2+↑(cap p) := by
  constructor
  · exact Int.lt_of_not_ge (fun r => (front h pos t).different (inside h p t _ r))
  unfold edge
  have u := (first (ray x t) (ray (view x p) t) (2*(t/5)+2+cap p)).1
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Wake
