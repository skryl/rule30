import Rule30.CompassGrowthCounterStoredCrop

/-!
One persistent natural number. Decrement it every tick. At zero
read a current finite crop, emit the gated alarm and reload from
that crop. This counts stored state between ticks. Reloading still
uses the full observation algorithm and its transient arithmetic.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock

def tick (s : Crop) (r : Nat) := if r=0 then jump (align s) else r-1

def remaining (s : Nat → Crop) (r : Nat) : Nat → Nat
  | 0 => r
  | t+1 => tick (s t) (remaining s r t)

def fire (s : Nat → Crop) (r t : Nat) :=
  decide (remaining s r t=0) && alarm (align (s t))

variable {s : Nat → Crop} {r t : Nat}

theorem count (n : Nat) (h : n≤remaining s r t) :
    remaining s r (t+n)=remaining s r t-n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [←Nat.add_assoc,remaining,tick,ih (by omega),if_neg (by omega)]
    omega

theorem start_at (s : Nat → Crop) (r : Nat) :
    remaining s r r=0 ∧ ∀ j<r, remaining s r j≠0 := by
  have e (n : Nat) (l : n≤r) : remaining s r n=r-n := by
    have d := count (s:=s) (r:=r) (t:=0) n l
    rw [Nat.zero_add] at d
    exact d
  refine ⟨by rw [e _ (Nat.le_refl _)];omega,?_⟩
  intro j l
  rw [e _ (by omega)]
  omega

theorem next_at (h : remaining s r t=0) :
    let u := t+1+jump (align (s t))
    remaining s r u=0 ∧ ∀ j, t<j → j<u → remaining s r j≠0 := by
  have a : remaining s r (t+1)=jump (align (s t)) := by rw [remaining,tick,if_pos h]
  constructor
  · rw [count _ (Nat.le_of_eq a.symm),a,Nat.sub_self]
  intro j l b
  let n := j-(t+1)
  have d := count (s:=s) (r:=r) (t:=t+1) n (by unfold n;omega)
  rw [show t+1+n=j by unfold n;omega,a] at d
  unfold n at d
  omega

theorem exact_dates (s : Nat → Crop) (r : Nat) (date : Nat → Nat)
    (first : date 0=r)
    (step : ∀ n, date (n+1)=date n+1+jump (align (s (date n)))) (t : Nat) :
    remaining s r t=0 ↔ ∃ n, t=date n := by
  have zero (n : Nat) : remaining s r (date n)=0 := by
    induction n with
    | zero => rw [first];exact (start_at s r).1
    | succ n ih => rw [step];exact (next_at ih).1
  have interval (i : Nat) : i<r ∨ ∃ n, date n≤i ∧ i<date (n+1) := by
    induction i with
    | zero =>
      by_cases a : 0<r
      · exact Or.inl a
      exact Or.inr ⟨0,by omega,by rw [step];omega⟩
    | succ i ih =>
      by_cases a : i+1<r
      · exact Or.inl a
      right
      rcases ih with b|⟨n,l,h⟩
      · exact ⟨0,by omega,by rw [step];omega⟩
      by_cases y : i+1<date (n+1)
      · exact ⟨n,by omega,y⟩
      exact ⟨n+1,by omega,by rw [step];omega⟩
  constructor
  · intro h
    rcases interval t with y|⟨n,l,b⟩
    · exact False.elim ((start_at s r).2 _ y h)
    by_cases a : t=date n
    · exact ⟨n,a⟩
    rw [step] at b
    exact False.elim ((next_at (zero n)).2 t (by omega) b h)
  rintro ⟨n,rfl⟩
  exact zero n

theorem reloaded (s : Nat → Crop) {g : Nat} (h : jump (align (s 0))=g)
    (t : Nat) (a : 0<t) : remaining s 0 t=remaining s (g+1) t := by
  cases t with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simp [remaining,tick,h]
    | succ n ih => rw [remaining,ih (by omega)];rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock
