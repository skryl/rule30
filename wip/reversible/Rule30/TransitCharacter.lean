import Rule30.TransitTapLaw

/-!
A Boolean character of each admissible toggle survives every
unitriangular change of input variables. Splitting off the first
input relates the characters of the two resulting tests.
-/
namespace Rule30.Controlled.Exact.Lift
open Arithmetic

def corner : Nat → Test → Bool
  | 0, f => f (fun _ => false)
  | 1, f => delta 0 f (fun _ => false)
  | i+2, f => corner i (delta (i+1) f)

def fixBit (b : Bool) (f : Test) : Test := f ∘ push b

variable {i j : Nat} {f g : Test} {u : Transform}

theorem corner_plus (i : Nat) (f g : Test) :
    corner i (plus f g) = (corner i f ^^ corner i g) := by
  induction i using Nat.strongRecOn generalizing f g with
  | ind i ih =>
    match i with
    | 0 => rfl
    | 1 => rw [corner,delta_plus];rfl
    | i+2 => rw [corner,delta_plus,ih i (by omega)];rfl

theorem corner_after (s : Admissible i f) (a : Unitriangular u) :
    corner i (f ∘ u) = corner i f := by
  have exchange {f : Test} (j : Nat) (h : Small (j+1) f) :
      delta j (f ∘ u) = (delta j f) ∘ u := by
    funext x
    simp only [delta,Function.comp_apply,h _ _ (flip_under a x j)]
  induction i using Nat.strongRecOn generalizing f with
  | ind i ih =>
    match i with
    | 0 => exact s.small _ _ (fun _ lt => False.elim (Nat.not_lt_zero _ lt))
    | 1 =>
      rw [corner,exchange 0 s.small,corner]
      exact small_delta s.small _ _ (fun _ lt => False.elim (Nat.not_lt_zero _ lt))
    | i+2 =>
      rw [corner,exchange (i+1) s.small,corner]
      exact ih i (by omega) s.2

def rest (x : Tape) : Tape := fun i => x (i+1)

theorem push_rest (x : Tape) : push (x 0) (rest x) = x := by
  funext i;cases i <;> rfl

theorem push_agree {x y : Tape} (e : Agree i x y) (b : Bool) :
    Agree (i+1) (push b x) (push b y) := by
  intro j lt
  cases j with
  | zero => rfl
  | succ j => exact e j (by omega)

theorem rest_agree {x y : Tape} (e : Agree (i+1) x y) :
    Agree i (rest x) (rest y) := fun j lt => e (j+1) (by omega)

theorem small_split :
    Small (i+1) f ↔ ∀ b, Small i (fixBit b f) := by
  constructor
  · exact fun h b _ _ e => h _ _ (push_agree e b)
  intro h x y e
  have p := h (x 0) _ _ (rest_agree e)
  simp only [fixBit,Function.comp_apply,push_rest] at p
  rwa [e 0 (by omega),push_rest] at p

theorem delta_split (f : Test) (i : Nat) (b : Bool) :
    fixBit b (delta (i+1) f) = delta i (fixBit b f) := by
  have eq (x : Tape) :
      Transit.Integrals.flip (push b x) (i+1) = push b (Transit.Integrals.flip x i) := by
    funext j
    cases j <;> simp [Transit.Integrals.flip,push]
  funext x
  simp [fixBit,delta,eq]

theorem corner_split (s : Admissible (i+1) f) (b : Bool) :
    corner (i+1) f = if i%2=0 then
      corner i (fixBit b f) ^^ corner i (fixBit (!b) f)
    else corner i (fixBit b f) := by
  induction i using Nat.strongRecOn generalizing f with
  | ind i ih =>
    match i with
    | 0 =>
      have p : Transit.Integrals.flip (fun _ => false) 0 = push true (fun _ => false) := by
        funext j;cases j <;> rfl
      have q : (fun _ => false) = push false (fun _ => false) := by
        funext j;cases j <;> rfl
      change delta 0 f (fun _ => false) = _
      rw [delta,p]
      rw [show f (fun _ => false) = f (push false (fun _ => false)) from congrArg f q]
      cases b <;> first | rfl | exact Bool.xor_comm _ _
    | 1 =>
      change delta 1 f (fun _ => false) = delta 0 (fixBit b f) (fun _ => false)
      rw [← delta_split]
      exact s.2.small _ _ (fun _ lt => False.elim (Nat.not_lt_zero _ lt))
    | i+2 =>
      rw [corner,ih i (by omega) s.2,delta_split,delta_split,
        show (i+2)%2=i%2 by omega]
      rfl

theorem two_split :
    Admissible 2 f ↔ (∀ b, Admissible 1 (fixBit b f)) ∧
      corner 1 (fixBit false f) = corner 1 (fixBit true f) := by
  have eq (b : Bool) : corner 1 (fixBit b f) =
      delta 1 f (push b (fun _ => false)) := by
    rw [corner,← delta_split];rfl
  rw [eq,eq]
  constructor
  · intro h
    exact ⟨small_split.mp h.small,h.2.small _ _ (fun _ lt => False.elim (Nat.not_lt_zero _ lt))⟩
  rintro ⟨h,e⟩
  have p := (small_split (i:=1) (f:=f)).mpr (fun b => (h b).small)
  have z (x : Tape) : delta 1 f x = delta 1 f (push false (fun _ => false)) := by
    have r : delta 1 f x = delta 1 f (push (x 0) (fun _ => false)) :=
      small_delta p _ _ (by intro i lt;rw [show i=0 by omega];rfl)
    rw [r]
    cases x 0 <;> first | rfl | exact e.symm
  exact ⟨p,fun x y _ => (z x).trans (z y).symm⟩

theorem admissible_split :
    Admissible (i+1) f ↔ (∀ b, Admissible i (fixBit b f)) ∧
      (i%2=1 → corner i (fixBit false f) = corner i (fixBit true f)) := by
  induction i using Nat.strongRecOn generalizing f with
  | ind i ih =>
    match i with
    | 0 =>
      change Small 1 f ↔ (∀ b, Small 0 (fixBit b f)) ∧ _
      simp [small_split]
    | 1 => simpa using (two_split (f:=f))
    | i+2 =>
      rw [Admissible,small_split,ih i (by omega)]
      simp only [delta_split,show (i+2)%2=i%2 by omega]
      constructor
      · rintro ⟨h,p,q⟩
        exact ⟨fun b => ⟨h b,p b⟩,q⟩
      rintro ⟨h,q⟩
      exact ⟨fun b => (h b).1,fun b => (h b).2,q⟩

end Rule30.Controlled.Exact.Lift
