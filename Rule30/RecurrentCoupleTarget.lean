import Rule30.RecurrentCoupleDrive

/-!
The initial value at the receiver is fixed by the layout. It can
be replaced by an additional independent bit, turning the nonlinear
read into a controlled XOR on the very same right-moving ray.
-/
namespace Rule30.Recurrent.Couple

private theorem preset_bits (g : Bool) (e h : Pair) :
    (initial g e).testBit 624 = true ∧ (copied g e h).testBit 619 = false := by
  obtain ⟨u,v⟩ := e
  obtain ⟨w,z⟩ := h
  decide +revert +kernel

variable {x y : Row} {w : Bool} {n : Nat}

theorem Live.preset (h : Live x w) : x (readout w) = !w := by
  obtain ⟨z,g,e,f,a,rfl⟩ := h
  have b := preset_bits g e f
  rw [entered a e 624 (by decide),relayed a e f 619 (by decide)] at b
  cases w
  · exact b.1
  · exact b.2

theorem Readable.preset (h : Readable x w) : x (readout w) = !w := by
  obtain ⟨z,u,c⟩ := h
  have := read_bounds w
  exact (c _ (by omega) (by omega)).trans u.preset

theorem front (x y : Row) (i : Int) (h : ∀ j, i < j → j ≤ i+74 → x j = y j) :
    Ruler.frame x 37 i = (Ruler.frame y 37 i ^^ (x i ^^ y i)) := by
  let z : Row := fun j => if j=i then x j else y j
  have a : Ruler.frame x 37 i = Ruler.frame z 37 i := by
    unfold Ruler.frame
    apply light_cone
    intro j lo hi
    by_cases eq : j=i
    · simp [z,eq]
    · simp [z,eq,h j (by omega) (by omega)]
  rw [a]
  by_cases eq : x i = y i
  · have same : z=y := by funext j;by_cases e : j=i <;> simp [z,e,eq]
    simp [same,eq]
  · have u : Rightmost z y i := by
      refine ⟨?_,?_⟩
      · simpa [z] using eq
      · intro j hj
        simp [z,show j ≠ i by omega]
    have v := (Ruler.front u 37).1
    have p : (x i ^^ y i) = true := (show ∀ a b : Bool, a ≠ b → (a ^^ b) = true by decide) _ _ eq
    rw [p,Bool.xor_true]
    exact (show ∀ q r : Bool, q ≠ r → q = !r by decide) _ _ v

def target (x : Row) (i : Nat) (v : Bool) : Row :=
  fun j => if j=far i then v else x j

def targets (x : Row) (v : Nat → Bool) : Nat → Row
  | 0 => x
  | k+1 => target (targets x v k) k (v k)

theorem spacing {i j : Nat} (lt : i < j) : far j + 2300 < far i := by
  have := apart lt
  have := read_bounds (route i)
  have := read_bounds (route j)
  unfold far
  omega

theorem target_value (x : Row) (v : Nat → Bool) (k i : Nat) (lt : i < k) :
    targets x v k (far i) = v i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [targets,target]
    rcases Nat.lt_or_eq_of_le (by omega : i ≤ k) with q|q
    · have := spacing q
      rw [if_neg (by omega),ih q]
    · subst k;rw [if_pos rfl]

theorem only_targets (x : Row) (v : Nat → Bool) (k : Nat) (j : Int)
    (free : ∀ i < k, j ≠ far i) : targets x v k j = x j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [targets,target,if_neg (free k (by omega)),ih (fun i h => free i (by omega))]

theorem intact (x : Row) (v : Nat → Bool) (n i : Nat) (j : Int)
    (lo : far i < j) (hi : j ≤ far i+100) : targets x v n j = x j := by
  apply only_targets
  intro k _
  rcases Nat.lt_trichotomy i k with lt|eq|gt
  · have := spacing lt;omega
  · subst k;omega
  · have := spacing gt;omega

theorem Archive.targeted (a : Archive x n) (v : Nat → Bool) (i : Nat) (lt : i < n) :
    let y := targets x v n
    record y i = record x i ∧ y (far i) = v i ∧
    Ruler.frame y 37 (far i) = (v i ^^ (law (record x i) ^^ route i)) := by
  have p : x (far i) = !(route i) := (a.old i (by omega)).preset
  have s := slot_bounds (route i)
  have r := read_bounds (route i)
  dsimp only
  refine ⟨?_,target_value _ _ _ _ lt,?_⟩
  · rw [address,address,intact _ _ _ i _ (by unfold far location;omega)
      (by unfold far location;omega),intact _ _ _ i _ (by unfold far location;omega)
      (by unfold far location;omega)]
  rw [front _ x _ (fun j lo hi => intact x v n i j lo (by omega)),
    (a.read i (by omega)).2,p,target_value _ _ _ _ lt]
  generalize law (record x i) = b
  cases b <;> cases route i <;> cases v i <;> rfl

theorem Archive.untouched (a : Archive x n) (v : Nat → Bool) :
    Shield (localRow (targets x v n) n) (route n) ∧
    record (targets x v n) n = record x n ∧
    Line.Blank (targets x v n) := by
  have eq : ∀ j ≤ (400:Int), localRow (targets x v n) n j = localRow x n j := by
    intro j hi
    apply only_targets
    intro i lt
    have := apart lt
    have := read_bounds (route i)
    unfold far
    omega
  obtain ⟨z,r,h⟩ := a.active
  refine ⟨⟨_,r,fun j hi => (eq j hi).trans (h j hi)⟩,stored_eq eq _,?_⟩
  intro j hi
  rw [only_targets _ _ _ _ (by
    intro i _
    have := read_bounds (route i)
    unfold far base
    omega)]
  exact a.blank _ hi

end Rule30.Recurrent.Couple
