import Rule30.TrackSpoolDecide

/-! The first two counters ignore the sizes of the positive tokens.
If none of those tokens dies then no extra zero is created. A paired
high turn with even one zero must skip the first such zero, since
each preceding positive token has even width. -/
namespace Rule30.TrackSpool.Settle
set_option Elab.async false

def hot : Tokens → Nat
  | [] => 0
  | 0::v => hot v
  | (_+1)::v => hot v+1

def cold : Tokens → Nat
  | [] => 0
  | 0::v => cold v+1
  | (_+1)::v => cold v

def loose : Bool → Tokens → Nat
  | false, (_+1)::_ => 1
  | _, _ => 0

def Weak (u v : Tokens) := hot u<hot v ∨ (hot u=hot v ∧ cold u≤cold v)
def Strong (u v : Tokens) := hot u<hot v ∨ (hot u=hot v ∧ cold u<cold v)

theorem counts (u v : Tokens) :
    hot (u++v)=hot u+hot v ∧ cold (u++v)=cold u+cold v := by
  induction u with
  | nil => simp [hot,cold]
  | cons a u ih =>
    cases a <;> constructor <;> simp [hot,cold,ih.1,ih.2,Nat.add_right_comm]

theorem cooled (n : Nat) : hot (List.replicate n 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,hot,ih]

theorem unit (d : Nat) (r p q : Bool) (a : Nat) :
    Weak (single d r p q a).2 [a] := by
  cases a with
  | zero => cases q <;> simp [Weak,single,hot,cold]
  | succ n =>
    have h (k : Nat) : Weak (pack k) [n+1] := by
      cases k <;> simp [Weak,pack,hot,cold]
    cases r
    · exact h _
    cases q
    · left
      change hot (List.replicate (n+1) 0)<1
      rw [cooled];exact Nat.zero_lt_one
    exact h _

theorem bound (d : Nat) (r p q : Bool) (v : Tokens) :
    Weak (scan d r p q v).2 v := by
  induction v generalizing q with
  | nil => exact Or.inr ⟨rfl,Nat.le_refl _⟩
  | cons a v ih =>
    let b := single d r p q a
    have h : Weak b.2 [a] := unit d r p q a
    have l := ih b.1
    change Weak (b.2++(scan d r p b.1 v).2) ([a]++v)
    unfold Weak at *
    rw [(counts _ _).1,(counts _ _).1,(counts _ _).2,(counts _ _).2]
    omega

theorem first (d : Nat) (r : Bool) (v : Tokens) :
    Strong (scan d r true true (0::v)).2 (0::v) := by
  have h := bound d r true false v
  change Strong (scan d r true false v).2 (0::v)
  unfold Strong
  unfold Weak at h
  rw [hot,cold]
  omega

theorem strict (d : Nat) (v : Tokens) (h : cold v≠0) :
    Strong (scan d true true true v).2 v := by
  induction v with
  | nil => exact False.elim (h rfl)
  | cons a v ih =>
    cases a with
    | zero => exact first _ _ _
    | succ a =>
      have l := ih h
      have t := unit d true true true (a+1)
      let b := single d true true true (a+1)
      change Weak b.2 [a+1] at t
      change Strong (b.2++(scan d true true true v).2) ([a+1]++v)
      unfold Strong at *
      unfold Weak at t
      rw [(counts _ _).1,(counts _ _).1,(counts _ _).2,(counts _ _).2]
      omega

/-- A low turn preserves the initial 0. Even if the first token
is paired and positive it becomes a nonempty run of zeros. -/
theorem guard (d : Nat) (r : Bool) (v : Tokens) :
    loose false (scan d r false false v).2 ≤ loose r v := by
  cases v with
  | nil => cases r <;> exact Nat.le_refl _
  | cons n v =>
    cases n with
    | zero => cases r <;> exact Nat.le_refl _
    | succ n =>
      cases r
      · suffices h : ∀ u : Tokens, loose false u≤1 from h _
        rintro (_|⟨_|k,t⟩) <;> simp [loose]
      exact Nat.le_refl _

theorem upper (d : Nat) (r : Bool) (v : Tokens) (ne : v≠[])
    (continueRun : r=false ∨ cold v≠0) :
    0<loose r v ∨ Strong (scan d r true true v).2 v := by
  cases r
  · cases v with
    | nil => contradiction
    | cons a v =>
      cases a
      · exact Or.inr (first _ _ _)
      exact Or.inl Nat.zero_lt_one
  exact Or.inr (strict _ _ (continueRun.resolve_left (by decide)))

end Rule30.TrackSpool.Settle
