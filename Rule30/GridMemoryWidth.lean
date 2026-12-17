import Rule30.GridMemoryChoose

/-!
A one-way communication bound. Only the summary of the data word
is charged. The decoder has the complete interleaved switch word.
This partition differs from an earlier/later split of one stream.
-/
namespace Rule30.Grid.Interleaved
open Wire (Digits)
open Wire.Peres (Data)
open Wire.Stream (beginTime)
variable {σ : Type}

theorem count {n : Nat} (store : Digits → σ) (pool : List σ)
    (cover : ∀ x,store x∈pool)
    (inj : ∀ x z, store x=store z → Product.Same x z n) :
    2^n≤pool.length := by
  classical
  have unique (a b : Nat) (f : a<2^n) (g : b<2^n)
      (e : store a.testBit=store b.testBit) : a=b := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases d : k<n
    · exact inj _ _ e k d
    have l : 2^n≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le f l),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le g l)]
  have bound (k : Nat) (g : k≤2^n) (xs : List σ)
      (h : ∀ j<k,store j.testBit∈xs) : k≤xs.length := by
    induction k generalizing xs with
    | zero => omega
    | succ k ih =>
      have member := h k (by omega)
      have reduced : k≤(xs.erase (store k.testBit)).length := by
        apply ih (by omega)
        intro j l
        have d : store j.testBit≠store k.testBit :=
          fun e => Nat.ne_of_lt l (unique _ _ (by omega) (by omega) e)
        exact (List.mem_erase_of_ne d).mpr (h j (by omega))
      have := List.length_pos_of_mem member
      rw [List.length_erase_of_mem member] at reduced
      omega
  exact bound _ (Nat.le_refl _) _ (fun _ _ => cover _)

theorem read_capacity {m n q t h : Nat} (p : Data) (date : t=beginTime m+2*n+1+q)
    (e : t+1=2^h) (store : Digits → σ) (decode : σ → Digits → Bool → Bool)
    (pool : List σ) (cover : ∀ x,store x∈pool)
    (ok : ∀ x y u,bounded n y → decode (store x) y u=raw m p q t (packed n x u) y) :
    2^n≤pool.length := by
  apply count store pool cover
  intro x z eq
  apply Classical.byContradiction
  intro ne
  obtain ⟨y,u,g,a,b⟩ := choose p ne date e true false
  rw [←ok x y u g,eq,ok z y u g,b] at a
  cases a

theorem use_capacity {m n t h j : Nat} (p : Data) (date : t=beginTime m+2*n+1+3)
    (turn : 3*j=2*n+3) (e : t+1=2^h)
    (store : Digits → σ) (decode : σ → Digits → Bool)
    (pool : List σ) (cover : ∀ x,store x∈pool)
    (ok : ∀ x y,bounded (n+2) y →
      decode (store x) y=use m p j (packed (n+1) x false) y) :
    2^(n+1)≤pool.length := by
  apply count store pool cover
  intro x z eq
  apply Classical.byContradiction
  intro ne
  obtain ⟨i,l,f⟩ := earliest ne
  obtain ⟨y,g,_,a⟩ := gate p (fun _ => false) (by omega : i≤n)
    (packed_first f l false) date turn e
  have b : bounded (n+2) y := ⟨g _ (by omega),fun _ l => g _ (by omega)⟩
  exact a ((ok x y b).symm.trans ((congrArg (fun s => decode s y) eq).trans (ok z y b)))

end Rule30.Grid.Interleaved
