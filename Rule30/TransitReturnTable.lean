import Rule30.TransitReturnChild

/-!
A fixed controller occupies the low n cells. At each first return to its
initial state the suffix runs under one fixed action, obtained by descending
the return factors. A three-state record specifies which characters of this
action have to vanish.
-/
namespace Rule30.Controlled.Exact.Lift
open Arithmetic Codes

variable {n m : Nat} {s : Phase} {f g : Transform}

theorem Same.child (e : Same (n+1) f g) (t : Unitriangular g) (b : Bool) :
    Same n (Lift.child b f) (Lift.child b g) := by
  rw [Lift.child,Lift.child,e.chi (by omega : 0<n+1)]
  exact e.factors t b _

theorem Same.descend (e : Same (n+m) f g) (t : Unitriangular g) (x : Tape) :
    Same m (Lift.descend f x n) (Lift.descend g x n) := by
  induction n generalizing f g x with
  | zero =>
    rw [Nat.zero_add] at e
    exact e
  | succ n ih =>
    rw [Nat.succ_add] at e
    rw [← push_rest x,descend_succ,descend_succ]
    exact ih (e.child t _) (child_tri t _) _

theorem cycle (t : Unitriangular f) (x y : Tape) (n k : Nat) :
    iterate f (period f x n * k) (join n x y) =
      join n x (iterate (descend f x n) k y) := by
  induction n generalizing f x with
  | zero =>
    have z (v : Tape) : join 0 x v = v := by funext i;simp [join]
    rw [z,z,period.eq_1,Nat.one_mul];rfl
  | succ n ih =>
    rw [← push_rest x,join_push,join_push,child_period t,Nat.mul_assoc,
      child_iteration t,ih (child_tri t _),descend_succ]

def status (s : Phase) (b : Tape) : Nat → Phase
  | 0 => s
  | n+1 => (status s b n).advance (b n)

theorem status_clear (b : Tape) (n : Nat) :
    status .clear b n = (report b n).phase := by
  induction n with
  | zero => rfl
  | succ n ih => rw [status,ih];rfl

theorem status_push (s : Phase) (t : Unitriangular f) (b : Bool) (x : Tape) (n : Nat) :
    status s (tap f (push b x)) (n+1) =
      status (s.advance (chi f 0)) (tap (child b f) x) n := by
  induction n with
  | zero => rw [status.eq_2 _ _ 0,at_root t];rfl
  | succ n ih => rw [status,ih,child_tap t];rfl

theorem Profile.descend (h : Profile s (n+m) f) (x : Tape) :
    Profile (status s (tap f x) n) m (Lift.descend f x n) := by
  induction n generalizing f x s with
  | zero =>
    rw [Nat.zero_add] at h
    exact h
  | succ n ih =>
    rw [Nat.succ_add] at h
    rw [← push_rest x,descend_succ,status_push _ h.tri]
    exact ih (h.child _) _

/-- Extend a profile, doing nothing on additional cells. -/
def clip (n : Nat) (f : Transform) : Transform := fun x i => if i<n then f x i else x i

theorem clip_same (n : Nat) (f : Transform) : Same n (clip n f) f :=
  fun _ _ hi => if_pos hi

theorem corner_zero (j : Nat) : corner j (fun _ => false) = false := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 => rfl
    | 1 => rfl
    | j+2 => exact ih j (by omega)

theorem Profile.clip (h : Profile s n f) (m : Nat) :
    Profile s m (Lift.clip n f) := by
  have z (i : Nat) (ge : n≤i) : toggle (Lift.clip n f) i = fun _ => false := by
    funext x
    simp [toggle,Lift.clip,Nat.not_lt.mpr ge]
  constructor
  · intro x y i e
    by_cases lt : i<n
    · simp only [Lift.clip,if_pos lt]
      exact h.tri _ _ _ e
    simp only [Lift.clip,if_neg lt]
  · intro i _
    by_cases lt : i<n
    · exact ((clip_same n f).symm.flat h.flat) _ lt
    rw [z i (by omega)]
    exact zero _
  intro i _ muted
  by_cases lt : i<n
  · rw [(clip_same n f).chi lt]
    exact h.sound _ lt muted
  rw [chi,z i (by omega),corner_zero]

/-- Replace the selected factor. Retain the other one on the original cells. -/
theorem replace_child (h : Profile s (n+1) f) (b : Bool)
    (u : Profile (s.advance (chi f 0)) (n+m) g) (e : Same n g (child b f)) :
    ∃ a, Profile s ((n+1)+m) a ∧ Same (n+1) a f ∧ Same (n+m) (child b a) g := by
  rw [Nat.succ_add]
  unfold child at e
  cases c : chi f 0 with
  | false =>
    rw [c] at u e
    have v := (h.both b).clip (n+m)
    let a := assemble (n+m) (chi f 0) b g (clip n (factors b f true))
    have t : Profile s (n+m+1) a := build_profile _ h.allowed u v
    have same : Same (n+1) a f := by
      refine (table_iff t.tri h.tri b).mpr ⟨assembled_root ..,?_,?_⟩
      · rw [show factors b a false = g from assembled_left ..]
        exact e
      have r := assembled_right (n+m) (chi f 0) b u.tri v.tri
      exact fun x i hi => (r x i (by omega)).trans (clip_same _ _ x i hi)
    refine ⟨a,t,same,?_⟩
    rw [child,same.chi (by omega : 0<n+1),c,
      show factors b a false = g from assembled_left ..]
    exact Same.refl _ _
  | true =>
    rw [c] at u e
    have v := (h.first b).clip (n+m)
    let a := assemble (n+m) (chi f 0) b (clip n (factors b f false)) g
    have t : Profile s (n+m+1) a := build_profile _ h.allowed v u
    have r := assembled_right (n+m) (chi f 0) b v.tri u.tri
    have same : Same (n+1) a f := by
      refine (table_iff t.tri h.tri b).mpr ⟨assembled_root ..,?_,?_⟩
      · rw [show factors b a false = clip n (factors b f false) from assembled_left ..]
        exact clip_same _ _
      exact fun x i hi => (r x i (by omega)).trans (e x i hi)
    refine ⟨a,t,same,?_⟩
    rw [child,same.chi (by omega : 0<n+1),c]
    exact r

/-- Retain the entire controller table and prescribe the register action
seen at the first return to the chosen controller state. -/
theorem extend_return (h : Profile s n f) (x : Tape)
    (u : Profile (status s (tap f x) n) m g) :
    ∃ a, Profile s (n+m) a ∧ Same n a f ∧ Same m (descend a x n) g := by
  induction n generalizing f s x with
  | zero =>
    rw [Nat.zero_add]
    exact ⟨g,u,fun _ _ lt => by omega,Same.refl _ _⟩
  | succ n ih =>
    rw [← push_rest x,status_push _ h.tri] at u
    obtain ⟨a,p,t,v⟩ := ih (h.child (x 0)) (rest x) u
    obtain ⟨q,z,b,r⟩ := replace_child h (x 0) p t
    refine ⟨q,z,b,?_⟩
    rw [← push_rest x,descend_succ]
    exact (r.descend p.tri _).trans v

end Rule30.Controlled.Exact.Lift
