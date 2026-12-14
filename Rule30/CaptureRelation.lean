import Rule30.CaptureBlind

/-!
Select a relation on an arbitrarily wide generated word by a phase lag.
Each lag gives a physical comparison. For any two distinct words at
the same width, one of the lags distinguishes them.
-/
namespace Rule30.Capture.Relation
open Ruler Ruler.Tapped.Flow

variable (f g : Bits) (w : Nat)

def delta (k : Nat) := g k w ^^ g (k+1) w
def test (lag : Nat) (v : List Bool) := delta g w (dial f v w+lag)

theorem repeating (q : Digital g) (k : Nat) : delta g w (k+2^w)=delta g w k := by
  rw [delta,delta,show k+2^w+1=k+1+2^w by omega,q,q]
  cases g k w <;> cases g (k+1) w <;> rfl

theorem reduced (q : Digital g) (k : Nat) :
    delta g w (k%2^w)=delta g w k := by
  have e (m : Nat) : delta g w (k%2^w+2^w*m)=delta g w (k%2^w) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,← Nat.add_assoc,repeating _ _ q,ih]
  exact (show delta g w k=_ by
    have p := e (k/2^w)
    rw [Nat.mod_add_div] at p;exact p).symm

theorem current (p : Digital f) (q : Digital g) (k lag : Nat) :
    test f g w lag (word (f k) w)=delta g w (k+lag) := by
  rw [test,p.inverse _ k w (fun _ lt => (bit_word _ lt).symm),
    ←reduced g w q (k%2^w+lag),Nat.mod_add_mod,reduced g w q]

private theorem period (q : Digital g) (k h : Nat)
    (full : ∀ n, g (k+n+h) w=g (k+n) w) (pos : 0<h) :
    2^(w+1)≤h := by
  obtain ⟨i,m,eq⟩ := Ruler.decompose h pos
  have every (r : Nat) : g (k+h*r) w=g k w := by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.mul_succ,← Nat.add_assoc,full,ih]
  by_cases le : i≤w
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le le
    have bad := every (2^a)
    rw [eq,Nat.mul_right_comm,← Nat.pow_add,Nat.mul_succ,←Nat.add_assoc,
      ←Nat.mul_assoc _ 2 m,←Nat.pow_succ,q,
      q.stable (Nat.lt_succ_self (i+a)),Bool.not_eq_self] at bad
    contradiction
  have v := Nat.pow_le_pow_right (by decide : 0<2) (by omega : w+1≤i)
  rw [eq,Nat.mul_succ];omega

private theorem distinct (q : Digital g) {x y : Nat} (lt : x<y) (hi : y<2^w) :
    ∃ lag<2^w, delta g w (x+lag)≠delta g w (y+lag) := by
  apply Classical.byContradiction
  intro no
  have same (h : Nat) : delta g w (x+h)=delta g w (y+h) := by
    have p : delta g w (x+h%2^w)=delta g w (y+h%2^w) :=
      Classical.byContradiction (fun e => no ⟨_,Nat.mod_lt _ (Nat.pow_pos (by decide)),e⟩)
    rw [←reduced g w q (x+h%2^w),←reduced g w q (y+h%2^w),
      Nat.add_mod_mod,Nat.add_mod_mod,reduced g w q,reduced g w q] at p
    exact p
  have constant (h : Nat) :
      (g (x+h) w ^^ g (y+h) w)=(g x w ^^ g y w) := by
    induction h with
    | zero => rfl
    | succ h ih =>
      have e := same h
      rw [← Nat.add_assoc,← Nat.add_assoc]
      exact (show ∀ a b c d u : Bool, (a ^^ b)=(c ^^ d) →
        (a ^^ c)=u → (b ^^ d)=u by decide) _ _ _ _ _ e ih
  have per (h : Nat) : g (x+h+(y-x)*2) w=g (x+h) w := by
    have e := (constant h).trans (constant (h+(y-x))).symm
    rw [show x+(h+(y-x))=y+h by omega,show y+(h+(y-x))=x+h+(y-x)*2 by omega] at e
    exact (show ∀ a b c : Bool, (a ^^ b)=(b ^^ c) → c=a by decide) _ _ _ e
  have n := period _ _ q _ _ per (by omega)
  rw [Nat.pow_succ] at n
  omega

theorem separates (p : Digital f) (q : Digital g) {x y : List Bool}
    (hx : x.length=w) (hy : y.length=w) (ne : x≠y) :
    ∃ lag<2^w, test f g w lag x≠test f g w lag y := by
  have diff : dial f x w≠dial f y w := by
    intro e
    apply ne
    apply List.ext_getElem (hx.trans hy.symm)
    intro i u v
    have z := p.reads x w i (by omega)
    rw [e,p.reads y w i (by omega)] at z
    simpa only [bit,List.getElem?_eq_getElem u,List.getElem?_eq_getElem v,
      Option.getD_some] using z.symm
  rcases Nat.lt_or_gt_of_ne diff with a|a
  · exact distinct g w q a (small _ _ _)
  obtain ⟨n,b,h⟩ := distinct g w q a (small _ _ _)
  exact ⟨n,b,Ne.symm h⟩

end Rule30.Capture.Relation
