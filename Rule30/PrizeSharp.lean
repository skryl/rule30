import Rule30.PrizeFive
import Rule30.PrizeRigidity
import Rule30.Locality
import Rule30.Reader

/-!
The two variation slopes in PrizeRigidity are sharp. The orbit that
realizes successive five-gaps in the period-two investigation attains
both slopes at once. Any fixed part of the observation can be preserved
by cutting the periodic row down to a finite nonempty seed. The resulting
seed depends on the length of the observation.
-/

namespace Rule30.Prize.Sharp
open Rigidity

/-- Start from the two known columns of the period-ten orbit and use
left permutivity to recover the bit j sites left of the observed column. -/
private def bit : Nat → Nat → Bool
  | 0, t => decide (t%2 = 1)
  | 1, t => decide (t%10 ≠ 0)
  | j+2, t => localRule (bit (j+1) (t+1)) (bit (j+1) t) (bit j t)

private theorem backward (x : Row) (i : Int) (t : Nat) :
    run x t (i-1) = localRule (run x (t+1) i) (run x t i) (run x t (i+1)) := by
  rw [run, step]
  cases run x t (i-1) <;> cases run x t i <;> cases run x t (i+1) <;> decide

private theorem actual {x : Row}
    (pair : ∀ t, run x t 0 = decide (t%2=1) ∧ run x t (-1) = decide (t%10≠0))
    (j t : Nat) : run x t (-j) = bit j t := by
  induction j using Nat.strongRecOn generalizing t with
  | ind j ih =>
    match j with
    | 0 => exact (pair t).1
    | 1 => exact (pair t).2
    | j+2 =>
      rw [bit, show -(↑(j+2) : Int) = -↑(j+1)-1 by omega, backward,
        show -(↑(j+1) : Int)+1 = -↑j by omega,
        ih (j+1) (by omega), ih (j+1) (by omega), ih j (by omega)]

private theorem cycle (j t : Nat) : bit j (10+t) = bit j t := by
  induction j using Nat.strongRecOn generalizing t with
  | ind j ih =>
    match j with
    | 0 => simp [bit, show (10+t)%2 = t%2 by omega]
    | 1 => simp [bit]
    | j+2 =>
      rw [bit, Nat.add_assoc 10 t, ih (j+1) (by omega), ih (j+1) (by omega),
          ih j (by omega), bit]

private def event (j t : Nat) := bit j t ^^ bit j (t+1)

private theorem multiply (j k : Nat) :
    tally (event j) (10*k) = k * tally (event j) 10 := by
  have prepend (n : Nat) : tally (event j) (10+n) = tally (event j) 10 + tally (event j) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have repeat_ : event j (10+n) = event j n := by
        rw [event, cycle, Nat.add_assoc, cycle, event]
      rw [← Nat.add_assoc, tally, ih, repeat_, Nat.add_assoc]
      rfl
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm, prepend, ih, Nat.succ_mul, Nat.add_comm]

/-- From left to right the four counts at sites −5, −4, −1 and 0
are respectively 4k, 2k, 2k and 10k in the first 10k updates. -/
def Witness (x : Row) (k : Nat) :=
  changes x (-5) (10*k) = 4*k ∧ changes x (-4) (10*k) = 2*k ∧
  changes x (-1) (10*k) = 2*k ∧ changes x 0 (10*k) = 10*k

private theorem counts {x : Row} {k : Nat}
    (observed : ∀ j : Nat, j ≤ 5 → ∀ t ≤ 10*k, run x t (-j) = bit j t) : Witness x k := by
  have table : tally (event 5) 10 = 4 ∧ tally (event 4) 10 = 2 ∧
      tally (event 1) 10 = 2 ∧ tally (event 0) 10 = 10 := by decide +kernel
  have eq (j : Nat) (hj : j ≤ 5) :
      changes x (-j) (10*k) = tally (event j) 10 * k := by
    have same (t : Nat) (ht : t ≤ 10*k) : changes x (-j) t = tally (event j) t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [changes_next, ih (by omega), change, observed j hj t (by omega), observed j hj _ ht]
        rfl
    rw [same _ (Nat.le_refl _), multiply, Nat.mul_comm k]
  obtain ⟨a,b,c,d⟩ := table
  refine ⟨?_,?_,?_,?_⟩
  · simpa [a] using eq 5 (by decide)
  · simpa [b] using eq 4 (by decide)
  · simpa [c] using eq 1 (by decide)
  · simpa [d] using eq 0 (by decide)

/-- One periodic background realizes both extremal slopes at every scale. -/
theorem periodic : ∃ x : Row, (∀ j, x (j+155) = x j) ∧ ∀ k, Witness x k := by
  obtain ⟨x,spatial,pair⟩ := Center.Alt.Five.orbit
  exact ⟨x,spatial,fun _ => counts fun j _ t _ => actual pair j t⟩

def Bounded (x : Row) := ∃ a b : Int, Center.Edge x a ∧ ∀ j > b, x j = false

private theorem crop (x : Row) (n : Nat) :
    ∃ y, Bounded y ∧ ∀ i : Int, -8 ≤ i → i ≤ 0 → ∀ t ≤ n, run y t i = run x t i := by
  let a : Int := -9-n
  let b : Int := n
  let y : Row := fun j => if j = a then true else if a < j ∧ j ≤ b then x j else false
  refine ⟨y, ⟨a,b,⟨by simp [y], ?_⟩, ?_⟩, ?_⟩
  · intro j hj
    simp [y, show j ≠ a by omega, show ¬a < j by omega]
  · intro j hj
    simp [y, show j ≠ a by unfold a b at *; omega, show ¬j ≤ b by omega]
  · intro i lo hi t ht
    apply light_cone
    intro z left right
    simp [y, show z ≠ a by unfold a; omega,
      show a < z by unfold a; omega, show z ≤ b by unfold b; omega]

/-- For every observation length, a finite seed gives the same counts. -/
theorem finite (k : Nat) : ∃ y, Bounded y ∧ Witness y k := by
  obtain ⟨x,_,pair⟩ := Center.Alt.Five.orbit
  obtain ⟨y,bounded,same⟩ := crop x (10*k)
  exact ⟨y,bounded,counts (fun j hj t ht =>
    (same _ (by omega) (by omega) t ht).trans (actual pair j t))⟩

private theorem slope {u v b c : Nat}
    (h : v * (c * (2*(b+1))) ≤ u * (2*(b+1)) + b) : c*v ≤ u := by
  apply Nat.le_of_not_lt
  intro bad
  have le := Nat.mul_le_mul_right (2*(b+1)) (show u+1 ≤ c*v by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm c v, Nat.mul_assoc] at le
  omega

/-- No smaller rational multiplier, with any fixed additive constant,
works for all finite seeds and all horizons. -/
theorem right_optimal {u v b : Nat}
    (bound : ∀ x, Bounded x → ∀ i n, v * changes x (i+1) n ≤ u * changes x i n + b) :
    5*v ≤ u := by
  obtain ⟨x,finite_,_,_,a,d⟩ := finite (b+1)
  have h := bound x finite_ (-1) (10*(b+1))
  rw [show (-1 : Int)+1 = 0 by decide, a, d, show 10*(b+1) = 5*(2*(b+1)) by omega] at h
  exact slope h

theorem left_optimal {u v b : Nat}
    (bound : ∀ x, Bounded x → ∀ i n, v * changes x (i-1) n ≤ u * changes x i n + b) :
    2*v ≤ u := by
  obtain ⟨x,finite_,a,d,_,_⟩ := finite (b+1)
  have h := bound x finite_ (-4) (10*(b+1))
  rw [show (-4 : Int)-1 = -5 by decide, a, d, show 4*(b+1) = 2*(2*(b+1)) by omega] at h
  exact slope h

/-! The additive constants can be attained at every prescribed number
of changes. On the right an odd count saves four units. -/

private theorem equal_count {x y : Row} {i : Int} {n : Nat}
    (h : ∀ t ≤ n, run x t i = run y t i) : changes x i n = changes y i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [changes_next, changes_next, ih (fun t ht => h t (by omega))]
    simp only [change, h n (by omega), h (n+1) (by omega)]

private theorem tally_sum (f : Nat → Bool) (a b : Nat) :
    tally f (a+b) = tally f a + tally (fun k => f (a+k)) b := by
  induction b with
  | zero => simp [tally]
  | succ b ih => rw [← Nat.add_assoc, tally, ih, tally, Nat.add_assoc]

private theorem shifted {x : Row}
    (pair : ∀ t, run x t 0 = decide (t%2=1) ∧ run x t (-1) = decide (t%10≠0))
    (j a k r : Nat) :
    changes (run x a) (-j) (10*k+r) + tally (event j) a =
      k * tally (event j) 10 + tally (event j) (a+r) := by
  have eq : change (run x a) (-j) = fun t => event j (a+t) := by
    funext t
    rw [change, ← run_add, ← run_add, ← Nat.add_assoc, actual pair, actual pair]
    rfl
  have rep (t : Nat) : event j (10*k+t) = event j t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Nat.add_comm (10*k), Nat.add_assoc, ← ih]
      rw [event, Nat.add_assoc, cycle, cycle]
      rfl
  rw [changes, eq, Nat.add_comm, ← tally_sum, show a+(10*k+r) = 10*k+(a+r) by omega,
    tally_sum, multiply, funext rep]

/-- Tuning the last center sample leaves all earlier samples and the
whole right trace unchanged. -/
private theorem final_hold (x : Row) (n : Nat) :
    ∃ y, changes y (-1) (n+1) = changes x (-1) n ∧ changes y 0 (n+1) = changes x 0 (n+1) := by
  obtain ⟨y,earlier,final_,other⟩ : ∃ y : Row,
      (∀ t ≤ n, run y t (-1) = run x t (-1)) ∧ run y (n+1) (-1) = run x n (-1) ∧
      (∀ t ≤ n+1, run y t 0 = run x t 0) := by
    by_cases eq : run x (n+1) (-1) = run x n (-1)
    · exact ⟨x, by intros; rfl, eq, by intros; rfl⟩
    let y := Reader.flip x (n+2)
    have front := Reader.flip_front x (n+2)
    refine ⟨y, fun t ht => (front.after t).2 _ (by omega), ?_,
      fun t ht => (front.after t).2 _ (by omega)⟩
    have ne := (front.after (n+1)).1
    rw [show -(↑(n+2) : Int)+↑(n+1) = -1 by omega] at ne
    change run y (n+1) (-1) ≠ run x (n+1) (-1) at ne
    exact (show ∀ a b c : Bool, a ≠ b → b ≠ c → a = c by decide) _ _ _ ne eq
  refine ⟨y,?_,equal_count other⟩
  rw [changes_next, equal_count earlier, change, earlier n (by omega), final_]
  simp

/-- For every m, a finite seed attains the parity-sensitive upper bound
for its right neighbor. The construction uses exactly rightMax m ticks. -/
theorem right_attained (m : Nat) :
    ∃ y, Bounded y ∧ changes y (-1) (rightMax m) = m ∧ changes y 0 (rightMax m) = rightMax m := by
  obtain ⟨x,_,pair⟩ := Center.Alt.Five.orbit
  let k := m/2
  have split : m = 2*k ∨ m = 2*k+1 := by unfold k; omega
  have table : tally (event 1) 1 = 1 ∧ tally (event 1) 9 = 1 ∧ tally (event 1) 10 = 2 ∧
      tally (event 0) 1 = 1 ∧ tally (event 0) 10 = 10 ∧ tally (event 0) 11 = 11 := by
    decide +kernel
  obtain ⟨a,b,c,d,e,f⟩ := table
  obtain ⟨n,len,base,side⟩ : ∃ n, rightMax m = n+1 ∧
      changes (run x 1) (-1) n = m ∧ changes (run x 1) 0 (n+1) = n+1 := by
    rcases split with even | odd
    · have u := shifted pair 1 1 k 8
      have v := shifted pair 0 1 k 9
      simp only [Nat.reduceAdd, Int.natCast_one, Int.natCast_zero, Int.neg_zero] at u v
      rw [a, b, c] at u
      rw [d, e] at v
      refine ⟨10*k+8, by unfold rightMax; split <;> omega, by omega, ?_⟩
      rw [show 10*k+8+1 = 10*k+9 by omega]
      omega
    · have u := shifted pair 1 1 k 9
      have v := shifted pair 0 1 k 10
      simp only [Nat.reduceAdd, Int.natCast_one, Int.natCast_zero, Int.neg_zero] at u v
      rw [a, c] at u
      rw [d, e, f] at v
      refine ⟨10*k+9, by unfold rightMax; split <;> omega, by omega, ?_⟩
      rw [show 10*k+9+1 = 10*k+10 by omega]
      omega
  obtain ⟨z,main,adj⟩ := final_hold (run x 1) n
  obtain ⟨y,finite_,same⟩ := crop z (n+1)
  rw [len]
  exact ⟨y,finite_, (equal_count (same (-1) (by decide) (by decide))).trans (main.trans base),
    (equal_count (same 0 (by decide) (by decide))).trans (adj.trans side)⟩

/-- The columns seven and eight sites left of the alternating site
attain the left bound, with a four-tick phase shift for even m. -/
theorem left_attained (m : Nat) :
    ∃ y n, Bounded y ∧ changes y (-7) n = m ∧ changes y (-8) n = 2*m+2 := by
  obtain ⟨x,_,pair⟩ := Center.Alt.Five.orbit
  let k := m/2
  have split : m = 2*k ∨ m = 2*k+1 := by unfold k; omega
  have table : tally (event 7) 4 = 1 ∧ tally (event 7) 6 = 1 ∧ tally (event 7) 10 = 2 ∧
      tally (event 8) 4 = 2 ∧ tally (event 8) 6 = 4 ∧ tally (event 8) 10 = 4 := by
    decide +kernel
  obtain ⟨a,b,c,d,e,f⟩ := table
  obtain ⟨z,n,main,adj⟩ : ∃ z n, changes z (-7) n = m ∧ changes z (-8) n = 2*m+2 := by
    rcases split with even | odd
    · have u := shifted pair 7 4 k 2
      have v := shifted pair 8 4 k 2
      simp only [Nat.reduceAdd, show (↑(7:Nat) : Int) = 7 by rfl,
        show (↑(8:Nat) : Int) = 8 by rfl] at u v
      rw [a, b, c] at u
      rw [d, e, f] at v
      exact ⟨run x 4,10*k+2,by omega,by omega⟩
    · have u := shifted pair 7 0 k 6
      have v := shifted pair 8 0 k 6
      simp only [Nat.reduceAdd, show (↑(7:Nat) : Int) = 7 by rfl,
        show (↑(8:Nat) : Int) = 8 by rfl,
        show tally (event 7) 0 = 0 by rfl, show tally (event 8) 0 = 0 by rfl] at u v
      rw [b, c] at u
      rw [e, f] at v
      exact ⟨run x 0,10*k+6,by omega,by omega⟩
  obtain ⟨y,finite_,same⟩ := crop z n
  exact ⟨y,n,finite_, (equal_count (same (-7) (by decide) (by decide))).trans main,
    (equal_count (same (-8) (by decide) (by decide))).trans adj⟩

/-- The exact maximum for each side separately, allowing any finite
nonempty seed and observation length. The bounds hold even for infinite rows. -/
theorem maxima (m : Nat) :
    (∀ x i n, changes x i n = m →
      changes x (i-1) n ≤ 2*m+2 ∧ changes x (i+1) n ≤ rightMax m) ∧
    (∃ x i n, Bounded x ∧ changes x i n = m ∧ changes x (i-1) n = 2*m+2) ∧
    (∃ x i n, Bounded x ∧ changes x i n = m ∧ changes x (i+1) n = rightMax m) := by
  obtain ⟨x,n,f,a,b⟩ := left_attained m
  obtain ⟨y,g,c,d⟩ := right_attained m
  exact ⟨fun z i t h => h ▸ And.intro (left z i t) (right_parity z i t),
    ⟨x,-7,n,f,a,b⟩, ⟨y,-1,rightMax m,g,c,d⟩⟩

end Rule30.Prize.Sharp
