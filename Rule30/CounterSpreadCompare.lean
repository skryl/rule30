import Rule30.CounterSpreadResult

/-!
Compare the actual storage cells of two clocks, even if the locations
of their corresponding digits differ. A whole half-period without a
fresh split forces identical incoming streams forever.
-/
namespace Rule30.CounterSpread
open Carrier Clock

variable {x y : Row} {t p j k : Nat}

def Fresh (x y : Row) (j k : Nat) (t : Nat) :=
  ray x t j=ray y t k ∧ ray x (t+1) j ≠ ray y (t+1) k

def disagreement (x y : Row) (j k : Nat) (t : Nat) := ray x t j ^^ ray y t k

def drive (x : Row) (j t : Nat) := ray x t (j-2:Int)

theorem rising {f : Nat → Bool} (a : f t=false) (b : f (t+p)=true) :
    ∃ v : Nat, t≤v ∧ v<t+p ∧ f v=false ∧ f (v+1)=true := by
  induction p with
  | zero => simp [a] at b
  | succ p ih =>
    rw [←Nat.add_assoc] at b
    cases c : f (t+p)
    · exact ⟨_,by omega,by omega,c,b⟩
    obtain ⟨v,h,g,w⟩ := ih c
    exact ⟨v,h,by omega,w⟩

theorem circle {f : Nat → Bool} (hp : 0<p)
    (b : ∀ n, f (t+n+p)=f (t+n))
    (e : ∀ v : Nat, t≤v → v<t+p → ¬ (f v=false ∧ f (v+1)=true)) (n : Nat) :
    f (t+n)=f t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases u : p≤n
    · rw [show t+n=t+(n-p)+p by omega,b]
      exact ih _ (by omega)
    have z := b 0
    simp only [Nat.add_zero] at z
    cases a : f t <;> cases c : f (t+n) <;> try rfl
    · obtain ⟨v,l,h,g⟩ := rising a c
      exact False.elim (e v l (by omega) g)
    obtain ⟨v,l,h,g⟩ := rising (p:=p-n) c
      (by rw [show t+n+(p-n)=t+p by omega,z,a])
    exact False.elim (e v (by omega) (by omega) g)

theorem alternate (h : Tap x p j) (g : Tap y p k)
    (u : (j-1)*p≤t) (v : (k-1)*p≤t) :
    disagreement x y j k (t+p) = disagreement x y j k t := by
  rw [disagreement,disagreement,h.flip t u,g.flip t v]
  simp

theorem controls_equal (h : Tap x p j) (g : Tap y p k)
    (u : (j-1)*p≤t) (v : (k-1)*p≤t)
    (a : disagreement x y j k (t+1) = disagreement x y j k t) :
    drive x j t = drive y k t := by
  rw [disagreement,disagreement,advance,advance,h.guard u,g.guard v] at a
  exact (show ∀ b c d e : Bool,
    (localRule b false c ^^ localRule d false e)=(c ^^ e) → b=d by decide) _ _ _ _ a

theorem synchronized (h : Tap x p j) (g : Tap y p k) (hp : 0<p)
    (u : (j-1)*p≤t) (v : (k-1)*p≤t)
    (a : ∀ w : Nat, t≤w → w<t+p → ¬ Fresh x y j k w) :
    ∀ w : Nat, t≤w → drive x j w=drive y k w := by
  have f (n : Nat) : disagreement x y j k (t+n)=disagreement x y j k t := by
    apply circle hp (fun _ => alternate h g (by omega) (by omega)) _ n
    intro w l r q
    apply a w l r
    exact (show ∀ b c d e : Bool, (b ^^ c)=false ∧ (d ^^ e)=true →
      b=c ∧ d≠e by decide) _ _ _ _ q
  intro w l
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  apply controls_equal h g (by omega) (by omega)
  rw [Nat.add_assoc,f,f]

end Rule30.CounterSpread
