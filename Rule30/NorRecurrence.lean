import Rule30.NorHistory
import Rule30.BlockReturn

/-!
On any prescribed finite observation width there are arbitrarily
many alternating gate visits to one right-moving address. Equal
phases of these visits restore every possible local block, including
two independently changed gate inputs.
-/
namespace Rule30.NorSweep
open Counter BlockReturn

private def count (m : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => count m k * (m+1)

private theorem many (m : Nat) (f : Nat → Nat) (small : ∀ i, f i < m) (n : Nat) :
    ∃ p : Nat → Nat, (∀ i ≤ n, p i < count m n) ∧
      (∀ i j, i < j → j ≤ n → p i < p j) ∧ (∀ i ≤ n, f (p i) = f (p 0)) := by
  induction n generalizing f with
  | zero => exact ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,by intros;omega,fun _ _ => rfl⟩
  | succ n ih =>
    have twins (k : Nat) : ∃ a b, k*(m+1) ≤ a ∧ a < b ∧ b < (k+1)*(m+1) ∧
        f a = f b := by
      obtain ⟨a,b,lt,le,eq⟩ := Cascade.duplicate m (fun i => f (k*(m+1)+i)) (fun _ => small _)
      exact ⟨k*(m+1)+a,k*(m+1)+b,by omega,by omega,by rw [Nat.succ_mul];omega,eq⟩
    let a := fun k => Classical.choose (twins k)
    let b := fun k => Classical.choose (Classical.choose_spec (twins k))
    have chosen (k : Nat) : k*(m+1) ≤ a k ∧ a k < b k ∧ b k < (k+1)*(m+1) ∧
        f (a k) = f (b k) := Classical.choose_spec (Classical.choose_spec (twins k))
    obtain ⟨p,lim,order,same⟩ := ih (fun k => f (a k)) (fun _ => small _)
    have before {i j : Nat} (h : i < j) (hj : j ≤ n) : a (p i) < a (p j) := by
      have d : (p i+1)*(m+1) ≤ p j*(m+1) := Nat.mul_le_mul_right (m+1) (order i j h hj)
      have x := chosen (p i)
      have y := chosen (p j)
      omega
    refine ⟨fun i => if i ≤ n then a (p i) else b (p n),?_,?_,?_⟩
    · intro i hi
      have bound {j : Nat} (hj : j ≤ n) : b (p j) < count m (n+1) := by
        rw [count]
        exact Nat.lt_of_lt_of_le (chosen _).2.2.1 (Nat.mul_le_mul_right _ (lim _ hj))
      dsimp only
      split
      · rename_i le
        exact Nat.lt_trans (chosen _).2.1 (bound le)
      exact bound (Nat.le_refl _)
    · intro i j lt hj
      dsimp only
      rw [if_pos (by omega : i ≤ n)]
      split
      · exact before lt (by omega)
      by_cases eq : i=n
      · rw [eq];exact (chosen _).2.1
      exact Nat.lt_trans (before (by omega : i < n) (Nat.le_refl _)) (chosen _).2.1
    · intro i hi
      dsimp only
      rw [if_pos (Nat.zero_le n)]
      split
      · exact same _ (by omega)
      exact (chosen _).2.2.2.symm.trans (same _ (Nat.le_refl _))

private def join (B a b : Nat) := a + B*b

private theorem joined {B a b k : Nat} (ha : a < B) (hb : b < k) :
    join B a b < B*k := by
  have q := Nat.mul_le_mul_left B hb
  rw [Nat.mul_succ] at q
  unfold join
  omega

private theorem split_join {B a b c d : Nat} (ha : a < B) (hc : c < B)
    (eq : join B a b = join B c d) : a = c ∧ b = d := by
  constructor
  · simpa [join,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc]
      using congrArg (· % B) eq
  have pos : 0 < B := by omega
  simpa [join,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hc]
    using congrArg (· / B) eq

/-- Enough sites for the present gate and d further NOR operations. -/
def width (d : Nat) := 3 + 2*d
def left (j : Int) (d : Nat) := j - 1 - 2*d

theorem width_end (j : Int) (d : Nat) : left j d + ↑(width d) = j+2 := by
  unfold left width
  omega

/-- n+1 pairs of visits. In each pair an actual 0 command gives a
high NOR result, then an actual 1 command gives a low NOR result.
Each first visit has the same return map on the entire designated
block. The same holds among the second visits. -/
structure Schedule (f : Family) (d n : Nat) where
  offset : Nat
  pick : Nat → Nat
  order : ∀ {i j}, i < j → j ≤ n → pick i < pick j
  on : ∀ k ≤ n, warm (f.index (2*pick k+1)) ≤ offset
  pair : ∀ k ≤ n, Contrast (f.index (2*pick k)) (f.index (2*pick k+1)) offset
  revisit : ∀ (a : Nat), a ≤ 1 → ∀ i j, i ≤ j → j ≤ n →
    Returned one (left (f.site offset) d) (width d)
      (f.time (2*pick i+a) offset) (f.time (2*pick j+a) offset)

private theorem envelope (f : Family) {i j s r : Nat} (h : i < j) (le : s ≤ r) :
    f.time i s ≤ f.time j r := by
  have a := f.later h s
  unfold Family.time visit at *
  omega

theorem Family.recurs (f : Family) (d n lower : Nat) :
    ∃ q : Schedule f d n, lower ≤ q.offset := by
  let w := width d
  let B := bound w
  let M := B * (B*2)
  let N := count M n
  obtain ⟨s,large,late,pairs⟩ := f.alternations N lower
  have select (k : Nat) : ∃ e ≤ 1, k < N →
      Contrast (f.index (2*k)) (f.index (2*k+1)) (s+e) := by
    by_cases ok : k < N
    · obtain ⟨e,he,h⟩ := pairs _ ok
      exact ⟨e,he,fun _ => h⟩
    exact ⟨0,by decide,fun hk => (ok hk).elim⟩
  let phase := fun i => Classical.choose (select i)
  have spec (i : Nat) : phase i ≤ 1 ∧ (i < N →
      Contrast (f.index (2*i)) (f.index (2*i+1)) (s+phase i)) :=
    Classical.choose_spec (select i)
  let T := f.time (2*N) (s+1)
  let table := fun i a => code one (left (f.site (s+phase i)) d) w T
    (f.time (2*i+a) (s+phase i))
  have fits (i a : Nat) : table i a < B := BlockReturn.small _ _ _ _ _
  let label := fun k => join B (table k 0) (join B (table k 1) (phase k))
  obtain ⟨p,less,order,same⟩ := many M label
    (fun i => joined (fits i 0) (joined (fits i 1) (Nat.lt_succ_of_le (spec i).1))) n
  have lim (i : Nat) (hi : i ≤ n) : p i < N := less i hi
  have match_ (i : Nat) (hi : i ≤ n) :
      table (p i) 0 = table (p 0) 0 ∧
      table (p i) 1 = table (p 0) 1 ∧ phase (p i) = phase (p 0) := by
    have h := split_join (fits (p i) 0) (fits (p 0) 0) (same _ hi)
    exact ⟨h.1,split_join (fits _ 1) (fits _ 1) h.2⟩
  let r := s+phase (p 0)
  have formatted (i a : Nat) (hi : i ≤ n) (ha : a ≤ 1) :
      code one (left (f.site r) d) w T (f.time (2*p i+a) r) = table (p 0) a := by
    have q := match_ i hi
    have eq : table (p i) a = table (p 0) a := by
      rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl
      · exact q.1
      · exact q.2.1
    unfold table at eq
    rwa [q.2.2] at eq
  refine ⟨⟨r,p,fun {_ _} h le => order _ _ h le,?_,?_,?_⟩,by dsimp [r];omega⟩
  · intro i hi
    have l := lim i hi
    have k := f.order (show 2*p i+1 < 2*N by omega)
    exact Nat.le_trans (warm_mono (Nat.le_of_lt k)) (by dsimp [r];omega)
  · intro i hi
    have q := (spec _).2 (lim i hi)
    rw [(match_ _ hi).2.2] at q
    exact q
  intro a ha i j ij hj
  have hi := Nat.le_trans ij hj
  have lt : f.time (2*p i+a) r ≤ f.time (2*p j+a) r := by
    by_cases eq : i=j
    · rw [eq];exact Nat.le_refl _
    have := order i j (by omega) hj
    exact Nat.le_of_lt (f.later (by omega) r)
  have cap : f.time (2*p j+a) r ≤ T := by
    have l := lim j hj
    exact envelope f (show 2*p j+a < 2*N by omega) (Nat.add_le_add_left (spec _).1 _)
  exact BlockReturn.returns lt cap
    ((formatted i a hi ha).trans (formatted j a hj ha).symm)

end Rule30.NorSweep
