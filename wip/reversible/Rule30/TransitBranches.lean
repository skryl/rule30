import Rule30.TransitCharacter

/-!
The two sections at a root have the same odd characters. This
characterizes exactly which pairs of sections can be assembled
into a table of zero clock residue.
-/
namespace Rule30.Controlled.Exact.Lift
open Arithmetic

def chi (f : Transform) (j : Nat) := corner j (toggle f j)

def branch (b : Bool) (f : Transform) : Transform := fun x => rest (f (push b x))

def glue (a b : Bool) (u v : Transform) : Transform :=
  fun x => push (a ^^ x 0) ((if x 0 = b then u else v) (rest x))

variable {i n : Nat} {f g : Transform}

theorem adm_plus {c d : Test} (h : Admissible i c) (l : Admissible i d) :
    Admissible i (plus c d) := by
  induction i using Nat.strongRecOn generalizing c d with
  | ind i ih =>
    have p := small_plus h.small l.small
    match i with
    | 0 => exact p
    | 1 => exact p
    | i+2 =>
      refine ⟨p,?_⟩
      rw [delta_plus]
      exact ih i (by omega) h.2 l.2

theorem toggle_comp (f g : Transform) (i : Nat) :
    toggle (g ∘ f) i = plus (toggle f i) (toggle g i ∘ f) := by
  funext x
  exact (show ∀ a b c : Bool, (a ^^ c) = ((b ^^ c) ^^ (a ^^ b)) by decide) _ _ _

theorem Flat.comp (h : Flat n f) (k : Flat n g) (a : Unitriangular f) :
    Flat n (g ∘ f) := by
  intro i lt
  rw [toggle_comp]
  exact adm_plus (h _ lt) ((k _ lt).after a)

theorem chi_comp (a : Unitriangular f) (k : Flat n g) (lt : i<n) :
    chi (g ∘ f) i = (chi f i ^^ chi g i) := by
  rw [chi,toggle_comp,corner_plus,corner_after (k _ lt) a]
  rfl

theorem flat_id (n : Nat) : Flat n id :=
  (flat_iff (fun _ _ _ _ => rfl)).mpr (recorded n [])

theorem Flat.power (h : Flat n f) (a : Unitriangular f) (p : Nat) : Flat n (iterate f p) := by
  induction p with
  | zero => exact flat_id _
  | succ p ih => exact ih.comp h (a.power p)

theorem Same.chi (h : Same n f g) (lt : i<n) : Lift.chi f i = Lift.chi g i := by
  rw [Lift.chi,Lift.chi,show toggle f i = toggle g i from
    funext (fun x => congrArg (fun b => b ^^ x i) (h x _ lt))]

theorem root_move (a : Unitriangular f) (b : Bool) (x : Tape) :
    f (push b x) = push (chi f 0 ^^ b) (branch b f x) := by
  have e := a (push b x) (fun _ => false) 0 (fun _ lt => by omega)
  change (f (push b x) 0 ^^ f (fun _ => false) 0) = (b ^^ false) at e
  funext i
  cases i with
  | zero =>
    change f (push b x) 0 = ((f (fun _ => false) 0 ^^ false) ^^ b)
    exact (show ∀ z u v : Bool, (z ^^ u) = (v ^^ false) → z = ((u ^^ false) ^^ v)
      by decide) _ _ _ e
  | succ i => rfl

theorem branch_tri (a : Unitriangular f) (b : Bool) : Unitriangular (branch b f) :=
  fun _ _ i e => a _ _ (i+1) (push_agree e b)

theorem glue_tri (a b : Bool) (u : Unitriangular f) (v : Unitriangular g) :
    Unitriangular (glue a b f g) := by
  intro x y i e
  cases i with
  | zero =>
    exact (show ∀ a x y : Bool, ((a ^^ x) ^^ (a ^^ y)) = (x ^^ y) by decide) _ _ _
  | succ i =>
    simp only [glue,push,e 0 (by omega)]
    split
    · exact u _ _ i (rest_agree e)
    exact v _ _ i (rest_agree e)

theorem glue_root (a b : Bool) (f g : Transform) : chi (glue a b f g) 0 = a := by
  change ((a ^^ false) ^^ false) = a
  simp

theorem glue_left (a b : Bool) (f g : Transform) : branch b (glue a b f g) = f := by
  funext x i
  simp [branch,glue,push,rest]
  rfl

theorem glue_right (a b : Bool) (f g : Transform) : branch (!b) (glue a b f g) = g := by
  funext x i
  simp [branch,glue,push,rest]
  rfl

theorem toggle_at (b : Bool) (f : Transform) (i : Nat) :
    fixBit b (toggle f (i+1)) = toggle (branch b f) i := rfl

theorem root_adm (u : Unitriangular f) : Admissible 0 (toggle f 0) := by
  intro x y e
  exact (show ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d)
    by decide) _ _ _ _ (u _ _ 0 e)

theorem flat_branch (u : Unitriangular f) (b : Bool) :
    Flat (n+1) f ↔ Flat n (branch b f) ∧ Flat n (branch (!b) f) ∧
      ∀ i, i<n → i%2=1 → chi (branch b f) i = chi (branch (!b) f) i := by
  constructor
  · intro h
    have p (i : Nat) (lt : i<n) := admissible_split.mp (h (i+1) (by omega))
    refine ⟨fun i lt => (p i lt).1 b,fun i lt => (p i lt).1 (!b),?_⟩
    intro i lt odd
    cases b
    · exact (p i lt).2 odd
    exact ((p i lt).2 odd).symm
  rintro ⟨l,r,e⟩ i lt
  cases i with
  | zero => exact root_adm u
  | succ i =>
    apply admissible_split.mpr
    refine ⟨?_,?_⟩
    · intro c
      by_cases s : c=b
      · subst c;exact l i (by omega)
      rw [show c= !b from (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ s]
      exact r i (by omega)
    intro odd
    cases b
    · exact e _ (by omega) odd
    exact (e _ (by omega) odd).symm

theorem chi_branch (h : Flat (n+1) f) (b : Bool) (lt : i<n) :
    chi f (i+1) = if i%2=0 then chi (branch b f) i ^^ chi (branch (!b) f) i
    else chi (branch b f) i :=
  corner_split (h (i+1) (by omega)) b

end Rule30.Controlled.Exact.Lift
