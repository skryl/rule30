import Rule30.ForwardRetake

/-!
An independent one-cell selector for every archived record.
A single simultaneous diagnostic can reprogram any subset.
Conjugating that change to tick zero gives an ordinary initial row
with the same periodic tails and the same observed continuation
through the next allocation.
-/
namespace Rule30.Twin.Dual.Bank.Gate
open RingScan

def retune (x : Tape) (f : Nat → Bool) : Nat → Tape
  | 0 => x
  | n+1 => replace (retune x f n) (base 0 n+14) (f n)

def diagnostic (s : Pair) (p : List Bool) (f : Nat → Bool) (n : Nat) :=
  retune (visible s p n 0) f (n+1)

def revise (s : Pair) (p : List Bool) (f : Nat → Bool) (n : Nat) :=
  steps (retune (phase (initialRow s p) n) f (n+1)) (6*slot 0 n)

variable (x : Tape) (f : Nat → Bool)

theorem changed {i n : Nat} (a : i<n) : retune x f n (base 0 i+14)=f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [retune,replace]
    by_cases t : i=n
    · subst i;rw [if_pos rfl]
    have u := distinct 0 (show i<n by omega)
    rw [if_neg (by omega),ih (by omega)]

theorem elsewhere (n j : Nat) (h : ∀ i<n,j≠base 0 i+14) :
    retune x f n j=x j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [retune,replace,if_neg (h n (by omega)),ih (fun k a => h k (by omega))]

theorem tuned {i n j : Nat} (a : i<n) (l : base 0 i≤j) (u : j<base 0 i+110) :
    retune x f n j=replace x (base 0 i+14) (f i) j := by
  by_cases t : j=base 0 i+14
  · subst j;rw [changed _ _ a,replace,if_pos rfl]
  rw [replace,if_neg t]
  apply elsewhere
  intro k _
  by_cases b : i<k
  · have := distinct 0 b;omega
  by_cases c : k<i
  · have := distinct 0 c;omega
  rw [show k=i by omega]
  exact t

variable (s : Pair) (p : List Bool)

theorem finite_revision (n j : Nat) (h : limit (n+1)≤j) :
    revise s p f n j=initialRow s p j := by
  have a : steps (phase (initialRow s p) n) (6*slot 0 n)=initialRow s p := cancel _ _
  conv => rhs;rw [← a]
  rw [limit,Nat.add_sub_cancel] at h
  apply local_steps
  intro k _ _
  apply elsewhere
  intro i b
  have := ordered 0 (show i≤n by omega)
  unfold base address at *
  omega

theorem revised (n j : Nat) (h : j<span 0 (n+1)) :
    frame 0 (revise s p f n) n 0 j=diagnostic s p f n j := by
  rw [timed _ _ _ _ _ h,count,Nat.add_zero,revise,reverse_cancel,diagnostic]
  have b : phase (initialRow s p) n j=visible s p n 0 j :=
    (timed _ _ _ 0 _ h).symm
  generalize n+1=k
  induction k with
  | zero => exact b
  | succ k ih => rw [retune,retune,replace,replace,ih]

theorem later_agreement (n t j : Nat) (h : j<span 0 (n+1)) :
    atTime (diagnostic s p f n) t j=atTime (frame 0 (revise s p f n) n 0) t j := by
  rw [run_eq,run_eq]
  exact local_steps _ _ (fun _ _ _ => (revised _ _ _ _ _ (by omega)).symm)

theorem window {i n : Nat} (a : i≤n) :
    ∃ y,Ready y (base 0 i) (stateAt s p i) (f i) ∧
      ∀ j<span 0 i,diagnostic s p f n j=y j := by
  let q := replace (phase (load s p (i+1)) i) (base 0 i+14) (f i)
  let z := diagnostic s p f n
  let y : Tape := fun j => if j<base 0 i then z j else q j
  have e : Ready q (base 0 i) (stateAt s p i) (f i) := (launched s p i).recode _
  refine ⟨y,⟨fun j h => ?_,?_⟩,fun j h => ?_⟩
  · rw [show y (base 0 i+j)=q (base 0 i+j) from if_neg (by omega),e.head _ h]
  · funext j
    rw [Loop.drop,show y (base 0 i+40+j)=q (base 0 i+40+j) from if_neg (by omega)]
    exact congrFun e.stock j
  by_cases t : j<base 0 i
  · exact (if_pos t : y j=z j).symm
  have z' : visible s p n 0 j=phase (load s p (i+1)) i j := archived s p a _ _ h
  rw [show y j=q j from if_neg t,diagnostic,tuned _ _ (i:=i) (by omega) (by omega) h]
  simp only [q,replace,z']

theorem retimed {i n m : Nat} (a : i≤n) (b : n≤m) (r j : Nat) (h : j<span 0 i) :
    frame 0 (revise s p f n) m r j=passes (diagnostic s p f n) r j := by
  have u := Nat.lt_of_lt_of_le h (wider 0 a)
  have v (k : Nat) (l : k<span 0 n) :
      phase (revise s p f n) n k=diagnostic s p f n k := by
    have w := Nat.lt_of_lt_of_le l (wider 0 (Nat.le_succ _))
    rw [← revised _ _ _ _ _ w,timed _ _ _ _ _ w]
    rfl
  rw [retained 0 _ b _ _ u,timed _ _ _ _ _ (Nat.lt_of_lt_of_le u (wider _ (by omega))),
    count,passes_add]
  exact Loop.prefix_equal v _ _ u

theorem independent {i n m : Nat} (a : i≤n) (b : n≤m) :
    let x := frame 0 (revise s p f n) m
    let j := base 0 i
    let u := stateAt s p i
    let v := result u (f i)
    ports (x 0) j=u ∧ x 0 (j+14)=f i ∧ x 1 (j+14)=v.a ∧ x 2 (j+32)=v.a ∧
      x 2 (j+34)=v.b ∧ ports (x 6) (j+70)=v := by
  obtain ⟨y,e,d⟩ := window f s p a
  have h : base 0 i+110≤span 0 i := Nat.le_refl _
  have w (r j : Nat) (u : j<span 0 i) :
      frame 0 (revise s p f n) m r j=passes y r j :=
    (retimed f s p a b r j u).trans (Loop.prefix_equal d r j u)
  dsimp only
  rw [read_ports (i:=base 0 i) (by omega) (w 0),w 0 _ (by omega),w 1 _ (by omega),
    w 2 _ (by omega),w 2 _ (by omega),read_ports (i:=base 0 i+70) (by omega) (w 6)]
  exact ⟨e.read.1,e.read.2,e.changes,e.intermediate.2.2.1,e.intermediate.2.2.2,e.transfer.read.1⟩

end Rule30.Twin.Dual.Bank.Gate
