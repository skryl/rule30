import Rule30.TransitLagGate

/-!
Give any two distinct lower positions as operands. A fixed context
for the other lower positions makes a selected higher position perform
an AND-controlled toggle up to polarity. Its old value and arbitrarily
many additional higher positions are freely prescribable at that beat.
All cases recur on one stream.
-/
namespace Rule30.Transit.Lag
open Arithmetic (Tape Agree)
open Ruler.Tapped.Flow (Bits Digital word dial small bit_word)

def Assignment (f : Bits) (a b n : Nat) (aux : Tape) (l r z : Bool)
    (u v : Bool) (tail : Tape) (m k : Nat) :=
  Agree n (f k) (branch aux a b u v) ∧
    (∀ j, n≤j → j<m → f k j=tail j) ∧
    f (k+1) n = (tail n ^^ (z ^^ ((u ^^ l) && (v ^^ r))))

def Gate (f : Bits) (a b n : Nat) :=
  ∃ aux l r z, ∀ u v tail m, n<m → ∃ k, k<2^m ∧
    ∀ d, Assignment f a b n aux l r z u v tail m (k+2^m*d)

variable {f : Bits} {a b n : Nat}

theorem assign (p : Digital f) (m : Nat) (w : Tape) :
    ∃ k, k<2^m ∧ ∀ d, Agree m (f (k+2^m*d)) w := by
  let v := word w m
  refine ⟨dial f v m,small _ _ _,fun d i lt => ?_⟩
  rw [p.stable lt,p.reads v m i lt]
  exact bit_word w lt

theorem operation (p : Digital f) (lt : a<b) (hi : b<n) : Gate f a b n := by
  obtain ⟨aux,l,r,z,h⟩ := gate (lookup.odd p p n) lt hi
  refine ⟨aux,l,r,z,fun u v tail m big => ?_⟩
  let w := fun i => if i<n then branch aux a b u v i else tail i
  obtain ⟨k,le,eq⟩ := assign p m w
  refine ⟨k,le,fun d => ?_⟩
  have lower : Agree n (f (k+2^m*d)) (branch aux a b u v) := by
    intro j low
    rw [eq d j (by omega)]
    simp [w,low]
  have upper (j : Nat) (l : n≤j) (u : j<m) : f (k+2^m*d) j=tail j := by
    rw [eq d j u]
    simp [w,Nat.not_lt.mpr l]
  refine ⟨lower,upper,?_⟩
  rw [← advance.follows p,advance,lookup.low f f n _ _ lower,h,upper n (by omega) big]

/-- One input on its own can set the higher toggle, up to polarity. -/
theorem dependence (p : Digital f) (lt : a<n) :
    ∃ aux : Tape, ∀ m, n<m → ∃ k t, k<2^m ∧ t<2^m ∧
      Agree m (f k) aux ∧ Agree m (f t) (Integrals.flip aux a) ∧
      f (k+1) n≠f (t+1) n := by
  obtain ⟨aux,h⟩ := essential (lookup.odd p p n) lt
  refine ⟨aux,fun m big => ?_⟩
  obtain ⟨k,lo,u⟩ := assign p m aux
  obtain ⟨t,hi,v⟩ := assign p m (Integrals.flip aux a)
  have e : Agree m (f k) aux := by simpa using u 0
  have d : Agree m (f t) (Integrals.flip aux a) := by simpa using v 0
  have same : f k n=f t n := by
    rw [e _ big,d _ big]
    simp [Integrals.flip,Nat.ne_of_gt lt]
  refine ⟨k,t,lo,hi,e,d,?_⟩
  rw [← advance.follows p,← advance.follows p,advance,advance,same,
    lookup.low f f n _ _ (show Agree n (f k) aux from fun i l => e i (by omega)),
    lookup.low f f n _ _ (show Agree n (f t) (Integrals.flip aux a) from
      fun i l => d i (by omega))]
  unfold Controlled.Exact.delta at h
  exact (show ∀ a b c : Bool, (a ^^ b)=true → (c ^^ a) ≠ (c ^^ b) by decide) _ _ _ h

end Rule30.Transit.Lag
