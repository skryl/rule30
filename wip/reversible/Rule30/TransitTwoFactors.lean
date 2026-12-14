import Rule30.TransitBranches

/-!
For any fixed value b of the first input, factor a return table
into its first child A and the product D of both children in
the order b, then !b. The phase specifies the exact two classes
to which A and D belong, independently of the root movement.
-/
namespace Rule30.Controlled.Exact.Lift
open Arithmetic

def muted : Phase → Nat → Prop
  | .clear, _ => False
  | .one, i => i%2=1
  | .blocked, _ => True

structure Profile (s : Phase) (n : Nat) (f : Transform) : Prop where
  tri : Unitriangular f
  flat : Flat n f
  sound : ∀ i, i<n → muted s i → chi f i = false

def factors (b : Bool) (f : Transform) : Bool → Transform
  | false => branch b f
  | true => branch (!b) f ∘ branch b f

def Allowed (s : Phase) (a : Bool) := s.allowed = false → a = false

variable {n i : Nat} {s : Phase} {f g : Transform}

theorem Same.flat (h : Same n f g) (a : Flat n f) : Flat n g := by
  intro i lt
  rw [show toggle g i = toggle f i from
    funext (fun x => congrArg (fun b => b ^^ x i) (h x _ lt).symm)]
  exact a _ lt

theorem Profile.copy (h : Profile s n f) (a : Unitriangular g) (e : Same n f g) :
    Profile s n g :=
  ⟨a,e.flat h.flat,fun _ lt p => (e.chi lt).symm.trans (h.sound _ lt p)⟩

def undoAt (n : Nat) (f : Transform) := iterate f (2^n-1)

theorem undoAt_right (a : Unitriangular f) (n : Nat) (x : Tape) :
    Agree n (f (undoAt n f x)) x := by
  have p := a.exponent n x
  rw [show 2^n=2^n-1+1 by have := Nat.pow_pos (a:=2) (n:=n) (by decide);omega] at p
  exact p

theorem undoAt_left (a : Unitriangular f) (n : Nat) (x : Tape) :
    Agree n (undoAt n f (f x)) x := by
  have p := a.exponent n x
  rw [show 2^n=1+(2^n-1) by have := Nat.pow_pos (a:=2) (n:=n) (by decide);omega,
    iterate_add] at p
  exact p

theorem unpair (a : Unitriangular f) (b : Unitriangular g) (p : Flat n f)
    (q : Flat n (g ∘ f)) : Flat n g := by
  have e : Same n ((g ∘ f) ∘ undoAt n f) g := fun x => b.preserve (undoAt_right a n x)
  exact e.flat ((p.power a _).comp q (a.power _))

theorem Profile.allowed (h : Profile s (n+1) f) : Allowed s (chi f 0) := by
  intro k
  apply h.sound 0 (by omega)
  cases s <;> simp [Phase.allowed,muted] at *

theorem paired_chi (a : Unitriangular f) (b : Bool) (h : Flat (n+1) f) (lt : i<n) :
    chi (factors b f true) i = (chi (branch b f) i ^^ chi (branch (!b) f) i) := by
  exact chi_comp (branch_tri a b) ((flat_branch a b).mp h).2.1 lt

theorem Profile.first (h : Profile s (n+1) f) (b : Bool) :
    Profile (s.advance false) n (factors b f false) := by
  refine ⟨branch_tri h.tri b,((flat_branch h.tri b).mp h.flat).1,?_⟩
  intro i lt m
  cases s <;> simp [muted,Phase.advance] at m
  have q := h.sound (i+1) (by omega) (by simp [muted])
  rwa [chi_branch h.flat b lt,m,if_neg (by decide)] at q

theorem Profile.both (h : Profile s (n+1) f) (b : Bool) :
    Profile (s.advance true) n (factors b f true) := by
  obtain ⟨l,r,p⟩ := (flat_branch h.tri b).mp h.flat
  have a := branch_tri h.tri b
  refine ⟨a.comp (branch_tri h.tri _),l.comp r a,?_⟩
  intro i lt m
  rw [paired_chi h.tri b h.flat lt]
  by_cases odd : i%2=1
  · rw [p i lt odd,Bool.xor_self]
  have z : muted s (i+1) := by
    cases s <;> simp [muted,Phase.advance] at m ⊢ <;> omega
  have q := h.sound _ (by omega) z
  rwa [chi_branch h.flat b lt,if_pos (by omega)] at q

theorem profile_iff (a : Unitriangular f) (b : Bool) :
    Profile s (n+1) f ↔ Allowed s (chi f 0) ∧
      Profile (s.advance false) n (factors b f false) ∧
      Profile (s.advance true) n (factors b f true) := by
  constructor
  · exact fun h => ⟨h.allowed,h.first b,h.both b⟩
  rintro ⟨z,l,r⟩
  have y : Flat n (branch (!b) f) := unpair l.tri (branch_tri a _) l.flat r.flat
  have h : Flat (n+1) f := by
    apply (flat_branch a b).mpr
    refine ⟨l.flat,y,?_⟩
    intro i lt odd
    have m : muted (s.advance true) i := by cases s <;> simp [muted,Phase.advance,odd]
    have e := (chi_comp l.tri y lt).symm.trans (r.sound i lt m)
    exact (show ∀ c d : Bool, (c ^^ d) = false → c=d by decide) _ _ e
  refine ⟨a,h,?_⟩
  intro i lt m
  cases i with
  | zero =>
    apply z
    cases s <;> simp [muted,Phase.allowed] at *
  | succ i =>
    have j : i<n := by omega
    rw [chi_branch h b j]
    split
    next even =>
      rw [← paired_chi a b h j]
      apply r.sound i j
      cases s <;> simp [muted,Phase.advance] at m ⊢
    next odd =>
      apply l.sound i j
      cases s <;> simp [muted,Phase.advance] at m ⊢ <;> omega

end Rule30.Controlled.Exact.Lift
