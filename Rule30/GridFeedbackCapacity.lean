import Rule30.GridFeedbackRead

/-!
Fix any program and all five argument cells. A decoder seeing
the interleaved switches separately must still distinguish all
2^N data words to predict one enable bit. Both ports have fixed
coordinates, and both words fit on an ordinary finite tape.
-/
namespace Rule30.Grid.Feedback.Read
open Logic (Ternary)
open Chain (Five)
open Wire (Digits)
open Wire.Head (differs)
open Interleaved (Allowed bounded packed)
open Transit.Integrals (flip)

theorem signal (g : Ternary) (h : Five) {x z : Digits} {n i d : Nat}
    (l : i≤n) (e : differs x z i) (c : date n+1=2^d) :
    ∃ v : Digits,bounded n v ∧ live g h n x v 3≠live g h n z v 3 := by
  let y : Digits := fun _ => false
  have a : date n=Wire.Stream.beginTime 0+2*(33+n)+1+3 := by
    rw [show Wire.Stream.beginTime 0=9 from rfl,date]
    omega
  obtain ⟨u,p,r⟩ := Interleaved.one_cell (Logic.packet 0) (switches g h y)
    (show 33+i≤33+n by omega) (moved g h e) a c
  let v : Digits := fun j => u (33+j)
  have f : switches g h v=u := by
    funext j
    by_cases b : j<33
    · rw [p j (by omega),switches,switches,if_pos b,if_pos b]
    rw [switches,if_neg b]
    unfold v
    rw [show 33+(j-33)=j by omega]
  have b (j : Nat) (l : j=0 ∨ n<j) : v j=false := by
    rw [show v j=u (33+j) from rfl,p _ (by omega),switches,if_neg (by omega)]
  refine ⟨v,⟨b _ (Or.inl rfl),fun j t => b _ (Or.inr t)⟩,?_⟩
  rw [visible,visible,f]
  exact r

theorem separates (g : Ternary) (h : Five) {x z : Digits} {n d : Nat}
    (ne : ¬Product.Same x z (n+1)) (c : date n+1=2^d) :
    ∃ v : Digits,bounded (n+1) v ∧ decision g h n x v≠decision g h n z v := by
  obtain ⟨i,l,e⟩ := Interleaved.earliest ne
  obtain ⟨v,p,r⟩ := signal g h (by omega : i≤n) e c
  by_cases f : decision g h n x v=decision g h n z v
  · refine ⟨flip v (n+1),⟨?_,?_⟩,?_⟩
    · rw [Transit.Integrals.flip,if_neg (by omega),p.1]
    · intro j a
      rw [Transit.Integrals.flip,if_neg (by omega),p.2 _ (by omega)]
    intro t
    have a := toggle g h n x v
    rw [f,t,toggle] at a
    exact r ((show ∀ a b : Bool,(!b)=(!a) → a=b by decide) _ _ a)
  exact ⟨v,⟨p.1,fun j a => p.2 j (by omega)⟩,f⟩

theorem capacity {σ : Type} (g : Ternary) (h : Five) {n d : Nat}
    (c : date n+1=2^d) (store : Digits → σ) (decode : σ → Digits → Bool)
    (pool : List σ) (cover : ∀ w,store w∈pool)
    (ok : ∀ x y,bounded (n+1) y →
      decode (store x) y=decision g h n (packed (n+1) x false) y) :
    2^(n+1)≤pool.length := by
  apply Interleaved.count store pool cover
  intro x z eq
  apply Classical.byContradiction
  intro bad
  have ne : ¬Product.Same (packed (n+1) x false) (packed (n+1) z false) (n+1) := by
    intro f
    apply bad
    intro j l
    simpa [packed,l] using f j l
  obtain ⟨v,b,r⟩ := separates g h ne c
  exact r ((ok x v b).symm.trans ((congrArg (fun s => decode s v) eq).trans (ok z v b)))

def last (k : Nat) := 2^(k+6)-40

theorem schedule (k : Nat) :
    k+25≤last k+1 ∧ date (last k)+1=2^(k+7) := by
  have e : k+64≤2^(k+6) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+6=k+6+1 by omega,Nat.pow_succ]
      omega
  rw [show k+7=k+6+1 by omega,Nat.pow_succ]
  unfold date last
  omega

theorem unbounded {σ : Type} (g : Ternary) (h : Five) (k : Nat)
    (store : Digits → σ) (decode : σ → Digits → Bool)
    (pool : List σ) (cover : ∀ w,store w∈pool)
    (ok : ∀ x y,bounded (last k+1) y →
      decode (store x) y=decision g h (last k) (packed (last k+1) x false) y) :
    2^(last k+1)≤pool.length :=
  capacity g h (schedule k).2 store decode pool cover ok

end Rule30.Grid.Feedback.Read
