import Rule30.TransitSpace
import Rule30.TransitTable

/-!
Return actions with a prescribed exterior destination. A visit is an
open condition. After restricting to a dense invariant open set the
truth value of every visit condition is locally constant.
-/
namespace Rule30.Transit
open Arithmetic

def path (x : X) : Nat → Word
  | 0 => []
  | n+1 => key x :: path (next x) n

theorem path_add (x : X) (a b : Nat) :
    path x (a+b) = path x a ++ path (steps x a) b := by
  induction a generalizing x with
  | zero => simp [steps,path]
  | succ a ih =>
    rw [Nat.succ_add,path,path,← steps_next,ih,List.cons_append]

theorem Near.path {n : Nat} {x y : X} (q : Near (2*n) x y) : path x n = path y n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have k : key x = key y := by unfold key; rw [q 0 (by omega), q 1 (by omega)]
    rw [Transit.path, Transit.path,k,ih (Near.next (Near.mono q (by omega)))]

theorem Near.steps {n r : Nat} {x y : X} (q : Near (r+2*n) x y) :
    Near r (steps x n) (steps y n) := by
  induction n generalizing r with
  | zero => exact Near.mono q (by omega)
  | succ n ih => exact Near.next (ih (Near.mono q (by omega)))

/-- The simultaneous return can be longer than the exterior period. -/
theorem joint_return (m : Nat) (x : X) :
    ∃ t, steps x (t+1) = x ∧ Equivalent m (path x (t+1)) [] := by
  obtain ⟨p,hp,h⟩ := periodic x
  have law (k : Nat) :
      steps x (p*k) = x ∧ ∀ y, scan (path x (p*k)) y = iterate (scan (path x p)) k y := by
    induction k with
    | zero => exact ⟨rfl,fun _ => rfl⟩
    | succ k ih =>
      rw [Nat.mul_succ,steps_add,path_add,ih.1,h]
      exact ⟨rfl,fun y => by rw [scan_append, ih.2,iterate]⟩
  have pos : 0 < p*2^m := Nat.mul_pos hp (Nat.pow_pos (by decide))
  refine ⟨p*2^m-1,?_⟩
  rw [show p*2^m-1+1=p*2^m by omega]
  exact ⟨(law _).1,fun y => by rw [(law _).2]; exact (packet _).exponent m _⟩

def Hit (T : Domain) (m : Nat) (x : X) (b : Word) : Prop :=
  ∃ t, T (steps x t) ∧ Equivalent m (path x t) b

variable {T : Domain} {m : Nat} {x y : X} {b c : Word}

theorem Hit.change (h : Hit T m x b) (q : Equivalent m b c) : Hit T m x c := by
  obtain ⟨t,u,a⟩ := h
  exact ⟨t,u,a.trans q⟩

theorem Hit.shift : Hit T m (next x) b ↔ Hit T m x (key x :: b) := by
  constructor
  · rintro ⟨t,u,a⟩
    refine ⟨t+1,?_,a.prepend [key x]⟩
    rwa [← steps_next]
  · rintro ⟨t,u,a⟩
    cases t with
    | zero =>
      obtain ⟨k,d,e⟩ := joint_return m x
      have eq : Equivalent m ([key x] ++ path (next x) k) ([key x] ++ b) := e.trans a
      exact ⟨k,by rw [steps_next,d]; exact u, eq.cancel⟩
    | succ t =>
      have eq : Equivalent m ([key x] ++ path (next x) t) ([key x] ++ b) := a
      exact ⟨t,by rwa [steps_next],eq.cancel⟩

theorem Hit.openTrue (o : IsOpen T) (m : Nat) (b : Word) :
    IsOpen (fun x => Hit T m x b) := by
  rintro x ⟨t,u,a⟩
  obtain ⟨r,rh⟩ := o _ u
  refine ⟨r+2*t,fun y q => ⟨t,rh _ (Near.steps q),?_⟩⟩
  rwa [← Near.path (Near.mono q (show 2*t ≤ r+2*t by omega))]

open Classical in
noncomputable def visit (T : Domain) (m : Nat) (x : X) (b : Word) :=
  decide (Hit T m x b)

theorem visit_iff : visit T m x b = true ↔ Hit T m x b := by
  simp [visit]

theorem visit_equiv (T : Domain) (x : X) (q : Equivalent m b c) :
    visit T m x b = visit T m x c := by
  unfold visit
  exact decide_eq_decide.mpr ⟨fun h => h.change q, fun h => h.change q.symm⟩

theorem visit_shift (T : Domain) (m : Nat) (x : X) (b : Word) :
    visit T m (next x) b = visit T m x (key x :: b) := by
  unfold visit
  exact decide_eq_decide.mpr Hit.shift

private theorem representatives (l : List Test) (P : Word → Prop) :
    ∃ S : List Word, ∀ u, P u → ∃ v, v ∈ S ∧ P v ∧ Same l u v := by
  induction l generalizing P with
  | nil =>
    by_cases h : ∃ u, P u
    · obtain ⟨u,q⟩ := h
      exact ⟨[u],fun _ _ => ⟨u,by simp,q,by simp [Same]⟩⟩
    · exact ⟨[],fun u hu => False.elim (h ⟨u,hu⟩)⟩
  | cons c l ih =>
    obtain ⟨A,a⟩ := ih (fun u => P u ∧ c u = false)
    obtain ⟨B,b⟩ := ih (fun u => P u ∧ c u = true)
    refine ⟨A++B,fun u p => ?_⟩
    cases e : c u
    · obtain ⟨v,k,⟨q,r⟩,j⟩ := a u ⟨p,e⟩
      exact ⟨v,List.mem_append_left _ k,q,j.cons (e.trans r.symm)⟩
    · obtain ⟨v,k,⟨q,r⟩,j⟩ := b u ⟨p,e⟩
      exact ⟨v,List.mem_append_right _ k,q,j.cons (e.trans r.symm)⟩

def Regular (T : Domain) (m : Nat) : Domain :=
  fun x => ∃ n, ∀ y, Near n x y → ∀ b, visit T m y b = visit T m x b

private theorem freeze (o : IsOpen T) (m : Nat) (S : List Word) (n : Nat) (x : X) :
    ∃ y r, Near n x y ∧ ∀ z, Near r y z → ∀ b, b ∈ S → visit T m z b = visit T m y b := by
  induction S with
  | nil => exact ⟨x,0,Near.refl _ _,fun _ _ _ h => by simp at h⟩
  | cons b S ih =>
    obtain ⟨y,r,q,h⟩ := ih
    by_cases j : ∃ z, Near (n+r) y z ∧ Hit T m z b
    · obtain ⟨z,p,u⟩ := j
      obtain ⟨k,e⟩ := Hit.openTrue o m b z u
      refine ⟨z,k+r,Near.trans q (Near.mono p (by omega)),fun w f v g => ?_⟩
      rcases List.mem_cons.mp g with rfl | g
      · exact (visit_iff.mpr (e _ (Near.mono f (by omega)))).trans (visit_iff.mpr u).symm
      · have eq := Near.mono p (show r≤n+r by omega)
        exact (h w (Near.trans eq (Near.mono f (by omega))) _ g).trans (h z eq _ g).symm
    · refine ⟨y,n+r,q,fun z p v g => ?_⟩
      rcases List.mem_cons.mp g with rfl | g
      · unfold visit
        exact decide_eq_decide.mpr ⟨fun u => False.elim (j ⟨z,p,u⟩),
          fun u => False.elim (j ⟨y,Near.refl _ _,u⟩)⟩
      · exact h z (Near.mono p (by omega)) _ g

theorem regular_dense (o : IsOpen T) (m : Nat) : Dense (Regular T m) := by
  intro n x
  obtain ⟨S,k⟩ := representatives (table m) (fun _ => True)
  obtain ⟨y,r,p,e⟩ := freeze o m S n x
  refine ⟨y,p,r,fun z q b => ?_⟩
  obtain ⟨c,u,_,h⟩ := k b trivial
  have a := (same_table m b c).mp h
  exact (visit_equiv T z a).trans ((e z q c u).trans (visit_equiv T y a).symm)

theorem regular_local (T : Domain) (m : Nat) (b : Word) :
    Local (Regular T m) (fun x => visit T m x b) := by
  rintro x ⟨n,h⟩
  refine ⟨n,fun y q => ⟨⟨n,fun z e w => ?_⟩,h y q b⟩⟩
  exact (h z (Near.trans q e) w).trans (h y q w).symm

theorem regular_invariant (T : Domain) (m : Nat) : Invariant (Regular T m) := by
  have prev (x : X) (d : Regular T m (next x)) : Regular T m x := by
    obtain ⟨n,h⟩ := d
    obtain ⟨p,_,r⟩ := joint_return m x
    refine ⟨n+2,fun y q b => ?_⟩
    have a := h (next y) (Near.next q) (path (next x) p ++ b)
    have k : key x = key y := by unfold key; rw [q 0 (by omega),q 1 (by omega)]
    rw [visit_shift,visit_shift,← k] at a
    have u : Equivalent m (key x :: (path (next x) p ++ b)) b := r.append b
    exact (visit_equiv T y u).symm.trans (a.trans (visit_equiv T x u))
  intro x d
  obtain ⟨p,h,e⟩ := periodic x
  have q : ∀ i y, Regular T m (steps y i) → Regular T m y := by
    intro i y
    induction i with
    | zero => exact fun w => w
    | succ i ih => exact fun w => ih (prev _ w)
  cases p with
  | zero => omega
  | succ p =>
    apply q p
    rwa [steps_next,e]

end Rule30.Transit
