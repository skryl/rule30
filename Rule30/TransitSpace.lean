import Rule30.Arithmetic

/-!
The space of eventually zero right exteriors in the moving Rule 30
frame. We use only prefix neighborhoods. All statements about open
sets are relative to this countable space of finite inputs.
-/
namespace Rule30.Transit
open Arithmetic

abbrev X := {x : Tape // ∃ n, ∀ i, n ≤ i → x i = false}

def zero : X := ⟨fun _ => false, 0, fun _ _ => rfl⟩

def cons (d : Bool) (x : X) : X :=
  ⟨fun i => match i with
    | 0 => d
    | j+1 => x.val j, by
      obtain ⟨n,h⟩ := x.property
      refine ⟨n+1, ?_⟩
      intro i hi
      cases i with
      | zero => omega
      | succ i => exact h i (by omega)⟩

def tail (x : X) : X :=
  ⟨fun i => x.val (i+1), by
    obtain ⟨n,h⟩ := x.property
    exact ⟨n, fun i hi => h _ (by omega)⟩⟩

@[simp] theorem tail_cons (d : Bool) (x : X) : tail (cons d x) = x := rfl

@[simp] theorem cons_tail (x : X) : cons (x.val 0) (tail x) = x := by
  apply Subtype.ext
  funext i
  cases i <;> rfl

def key (x : X) : Signal := (x.val 0, x.val 1)

def next (x : X) : X :=
  ⟨fun i => x.val i ^^ (x.val (i+1) || x.val (i+2)), by
    obtain ⟨n,h⟩ := x.property
    exact ⟨n, fun i hi => by dsimp only; rw [h _ hi, h _ (by omega), h _ (by omega)]; rfl⟩⟩

theorem next_cons (d : Bool) (x : X) :
    next (cons d x) = cons (d ^^ (x.val 0 || x.val 1)) (next x) := by
  apply Subtype.ext
  funext i
  cases i <;> rfl

theorem next_tail (x : X) : tail (next x) = next (tail x) := rfl

def steps (x : X) : Nat → X
  | 0 => x
  | t+1 => next (steps x t)

theorem steps_add (x : X) (a b : Nat) :
    steps x (a+b) = steps (steps x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg next ih

theorem steps_next (x : X) (a : Nat) :
    steps (next x) a = steps x (a+1) := by
  simpa [Nat.add_comm] using (steps_add x 1 a).symm

theorem steps_cons (x : X) (t : Nat) :
    ∃ p : Bool, ∀ d, steps (cons d x) t = cons (d ^^ p) (steps x t) := by
  induction t with
  | zero => exact ⟨false, fun d => by simp [steps]⟩
  | succ t ih =>
    obtain ⟨p,h⟩ := ih
    refine ⟨p ^^ ((steps x t).val 0 || (steps x t).val 1), ?_⟩
    intro d
    rw [steps, h, next_cons, Bool.xor_assoc, steps]

theorem support_period (x : X) (n : Nat) (h : ∀ i, n ≤ i → x.val i = false) :
    steps x (2^n) = x := by
  induction n generalizing x with
  | zero =>
    change next x = x
    apply Subtype.ext
    funext i
    change (x.val i ^^ (x.val (i+1) || x.val (i+2))) = x.val i
    rw [h _ (by omega), h _ (by omega), h _ (by omega)]; rfl
  | succ n ih =>
    have e := ih (tail x) (fun i hi => h _ (by omega))
    obtain ⟨p,hp⟩ := steps_cons (tail x) (2^n)
    have q (d : Bool) : steps (cons d (tail x)) (2^n*2) = cons d (tail x) := by
      rw [Nat.mul_two, steps_add, hp, e, hp, e]
      simp [Bool.xor_assoc]
    simpa [Nat.pow_succ] using q (x.val 0)

/-- Every finite exterior returns, starting with its initial state. -/
theorem periodic (x : X) : ∃ p, 0 < p ∧ steps x p = x := by
  obtain ⟨n,h⟩ := x.property
  exact ⟨2^n, Nat.pow_pos (by decide), support_period x n h⟩

abbrev Near (n : Nat) (x y : X) := Agree n x.val y.val

theorem Near.refl (n : Nat) (x : X) : Near n x x := fun _ _ => rfl

theorem Near.mono {n m : Nat} {x y : X} (e : Near m x y) (h : n ≤ m) :
    Near n x y := fun i hi => e i (by omega)

theorem Near.symm {n : Nat} {x y : X} (e : Near n x y) :
    Near n y x := fun i hi => (e i hi).symm

theorem Near.trans {n : Nat} {x y z : X} (e : Near n x y) (h : Near n y z) :
    Near n x z := fun i hi => (e i hi).trans (h i hi)

theorem Near.next {n : Nat} {x y : X} (h : Near (n+2) x y) :
    Near n (next x) (next y) := by
  intro i hi
  change (x.val i ^^ (x.val (i+1) || x.val (i+2))) =
    (y.val i ^^ (y.val (i+1) || y.val (i+2)))
  rw [h i (by omega), h (i+1) (by omega), h (i+2) (by omega)]

theorem Near.tail {n : Nat} {x y : X} (h : Near (n+1) x y) :
    Near n (tail x) (tail y) := fun i hi => h _ (by omega)

theorem Near.cons {n : Nat} {x y : X} (d : Bool) (h : Near n x y) :
    Near (n+1) (cons d x) (cons d y) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h i (by omega)

/-- Prefix-to-prefix transitivity in the extreme right-moving frame. -/
def Transitive : Prop :=
  ∀ n m (x y : X), ∃ z t, Near n x z ∧ Near m y (steps z t)

abbrev Domain := X → Prop

def IsOpen (D : Domain) : Prop := ∀ x, D x → ∃ n, ∀ y, Near n x y → D y

def Dense (D : Domain) : Prop := ∀ n x, ∃ y, Near n x y ∧ D y

def Invariant (D : Domain) : Prop := ∀ x, D x → D (next x)

def Local (D : Domain) (h : X → Bool) : Prop :=
  ∀ x, D x → ∃ n, ∀ y, Near n x y → D y ∧ h y = h x

theorem Invariant.steps {D : Domain} (s : Invariant D) {x : X} (d : D x) (t : Nat) :
    D (steps x t) := by
  induction t with
  | zero => exact d
  | succ t ih => exact s _ ih

theorem Invariant.prev {D : Domain} (s : Invariant D) {x : X} (d : D (next x)) :
    D x := by
  obtain ⟨p,hp,h⟩ := periodic x
  cases p with
  | zero => omega
  | succ p =>
    have q := s.steps d p
    rwa [steps_next,h] at q

theorem IsOpen.dense {D : Domain} (o : IsOpen D) (tr : Transitive)
    (s : Invariant D) {y : X} (d : D y) : Dense D := by
  intro n x
  obtain ⟨m,h⟩ := o _ d
  obtain ⟨z,t,e,u⟩ := tr n m x y
  refine ⟨z,e,?_⟩
  have p : ∀ i, D (steps z i) → D z := by
    intro i
    induction i with
    | zero => exact fun v => v
    | succ i ih => exact fun v => ih (s.prev v)
  exact p t (h _ u)

theorem Dense.inter {D E : Domain} (d : Dense D) (o : IsOpen D) (e : Dense E) :
    Dense (fun x => D x ∧ E x) := by
  intro n x
  obtain ⟨y,h,dy⟩ := d n x
  obtain ⟨m,l⟩ := o _ dy
  obtain ⟨z,q,ez⟩ := e (n+m) y
  exact ⟨z, Near.trans h (Near.mono q (by omega)), l z (Near.mono q (by omega)),ez⟩

theorem IsOpen.prepend {D : Domain} (o : IsOpen D) (d : Bool) :
    IsOpen (fun x => D (cons d x)) := by
  intro x dx
  obtain ⟨n,l⟩ := o _ dx
  exact ⟨n, fun y h => l _ (Near.mono (Near.cons d h) (by omega))⟩

theorem Dense.prepend {D : Domain} (e : Dense D) (d : Bool) :
    Dense (fun x => D (cons d x)) := by
  intro n x
  obtain ⟨y,h,dy⟩ := e (n+1) (cons d x)
  have q : y.val 0 = d := (h 0 (by omega)).symm
  refine ⟨tail y, Near.tail h, ?_⟩
  change D (cons d (tail y))
  rw [← q,cons_tail]
  exact dy

theorem Local.isOpen {D : Domain} {h : X → Bool} (l : Local D h) : IsOpen D := by
  intro x dx
  obtain ⟨n,k⟩ := l x dx
  exact ⟨n,fun y e => (k y e).1⟩

theorem Local.xor {D : Domain} {h k : X → Bool} (l : Local D h) (r : Local D k) :
    Local D (fun x => h x ^^ k x) := by
  intro x dx
  obtain ⟨n,a⟩ := l x dx
  obtain ⟨m,b⟩ := r x dx
  refine ⟨n+m,fun y e => ?_⟩
  exact ⟨(a y (Near.mono e (by omega))).1,
    by dsimp only; rw [(a y (Near.mono e (by omega))).2, (b y (Near.mono e (by omega))).2]⟩

theorem Local.constant {D : Domain} {h : X → Bool} (l : Local D h) (tr : Transitive)
    (s : Invariant D) (u : ∀ x, D x → h (next x) = h x) {x y : X} (dx : D x) (dy : D y) :
    h x = h y := by
  obtain ⟨n,a⟩ := l _ dx
  obtain ⟨m,b⟩ := l _ dy
  obtain ⟨z,t,j,k⟩ := tr n m x y
  have q : ∀ i, h (steps z i) = h z := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => exact (u _ (s.steps (a z j).1 i)).trans ih
  exact (a z j).2.symm.trans ((q t).symm.trans (b _ k).2)

end Rule30.Transit
