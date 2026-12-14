import Rule30.TransitCapacity

/-!
Entropy gap for the strided words in a travelling wave. Enough
distinct long blocks force all shorter words at one spatial offset.
A single sufficiently long cycle of the strided shift register gives
a numerical sufficient condition.
-/
namespace Rule30.Transit.Capacity
open Arithmetic

def rows (v : Tape) (k : Nat) (t : Nat) : Tape := fun i => v (i+t*k)

theorem covers {w : Nat → Tape} {m n s : Nat} (h : Exceeds w n s (cap m n)) :
    ∃ j, ∀ a, ∃ t, Matches m a (atOffset w t j) := by
  apply Classical.byContradiction
  intro bad
  apply upper (w:=w) (m:=m) _ n s h
  intro j
  apply Classical.byContradiction
  intro use
  apply bad
  refine ⟨j,fun a => ?_⟩
  apply Classical.byContradiction
  intro no
  exact use ⟨a,fun t v => no ⟨t,v⟩⟩

theorem rich_state {v : Tape} {k m n s : Nat} (q : Wave v k) (hk : 2 < k)
    (h : Exceeds (rows v k) n s (cap m n)) :
    ∃ z : X, ∀ y : X, ∃ t, Near m y (steps z t) := by
  obtain ⟨j,a⟩ := covers h
  let u : Tape := fun i => v (j+i)
  have r : Wave u k := by
    intro i
    unfold u
    simp only [← Nat.add_assoc]
    exact q _
  let N := m+2*2^k
  refine ⟨cut u N,fun y => ?_⟩
  obtain ⟨t,b⟩ := a y.val
  obtain ⟨l,lt,e⟩ := r.reduce hk t
  refine ⟨l,fun i hi => ?_⟩
  rw [r.inside N l i (by unfold N;omega),← e]
  unfold u
  rw [← Nat.add_assoc]
  exact b i hi

def Rich : Prop :=
  ∀ m, ∃ k v n s, 2 < k ∧ Wave v k ∧ Exceeds (rows v k) n s (cap m n)

theorem rich_physical (h : Rich) : Physical := by
  apply physical_iff_states.mpr
  intro m
  obtain ⟨k,v,n,s,hk,q,w⟩ := h m
  exact rich_state q hk w

private theorem separate {m i j : Nat} (lt : i < j) (le : j ≤ cap m m) :
    ¬ Matches m (Nat.testBit i) (Nat.testBit j) := by
  intro h
  have l : j < 2^m := by rw [← first_loss m];omega
  apply (Nat.ne_of_lt lt)
  apply Nat.eq_of_testBit_eq
  intro a
  by_cases u : a < m
  · exact h a u
  · have b := Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt u))
    rw [Nat.testBit_lt_two_pow b,Nat.testBit_lt_two_pow (Nat.lt_trans lt b)]

theorem rich_iff : Rich ↔ Physical := by
  refine ⟨rich_physical,fun p m => ?_⟩
  obtain ⟨k,hk,a,_,h⟩ := physical_iff_catalog.mp p m
  refine ⟨k,fill k hk a,m,0,hk,fill_wave k hk a,?_⟩
  let x (i : Nat) := cut i.testBit m
  let t (i : Nat) := Classical.choose (h (x i))
  have law (i j : Nat) (hj : j < m) :
      atOffset (rows (fill k hk a) k) (t i) 0 j = i.testBit j := by
    have b := (Classical.choose_spec (h (x i))).2 j hj
    simpa only [atOffset,rows,Nat.zero_add,t,x,cut,if_pos hj] using b
  refine ⟨t,fun i j lt le same => separate lt le (fun z hz => ?_)⟩
  rw [← law i z hz,← law j z hz]
  exact same _ hz

theorem backward {v : Tape} {k : Nat} (q : Wave v k) (hk : 2 < k)
    (a d : Nat) (same : ∀ i, i < k → v (i+a) = v (i+a+d)) :
    ∀ i, i < k → v i = v (i+d) := by
  induction a with
  | zero => exact same
  | succ a ih =>
    apply ih
    intro i hi
    cases i with
    | zero =>
      have u := same (k-1) (by omega)
      have b := same 0 (by omega)
      have c := same 1 (by omega)
      rw [show k-1+(a+1)=a+k by omega,show a+k+d=a+d+k by omega,q,q] at u
      rw [show 0+(a+1)=a+1 by omega,show a+1+d=a+d+1 by omega] at b
      rw [show 1+(a+1)=a+2 by omega,show a+2+d=a+d+2 by omega] at c
      rw [b,c] at u
      rw [Nat.zero_add]
      exact (show ∀ x y z : Bool, (x ^^ z) = (y ^^ z) → x = y by decide) _ _ _ u
    | succ i =>
      rw [show i+1+a=i+(a+1) by omega]
      exact same i (by omega)

/-- Check the first return to the initial k-bit word when stepping
by k places each time. -/
def LongCycle : Prop :=
  ∀ m, ∃ k v, 2 < k ∧ Wave v k ∧
    ∀ t, 0 < t → t ≤ cap m k → ¬ Matches k v (rows v k t)

theorem long_rich (h : LongCycle) : Rich := by
  intro m
  obtain ⟨k,v,hk,q,c⟩ := h m
  refine ⟨k,v,k,0,hk,q,fun i => i,fun i j lt le eq => ?_⟩
  apply c (j-i) (by omega) (by omega)
  apply backward q hk (i*k) ((j-i)*k)
  intro r hr
  have same := eq r hr
  simp only [atOffset,rows,Nat.zero_add] at same
  rw [Nat.add_assoc r (i*k),← Nat.add_mul,show i+(j-i)=j by omega]
  exact same

theorem long_physical (h : LongCycle) : Physical := rich_physical (long_rich h)

end Rule30.Transit.Capacity
