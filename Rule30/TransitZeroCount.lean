import Rule30.TransitOrientation
import Rule30.TransitPhysical

/-!
One temporal column suffices. To obtain all prefix transitions it
is enough to return to every prefix after seeing an odd number of
zeros in its first bit. The test includes the launch bit and excludes
the return bit.
-/
namespace Rule30.Transit.Cuts
open Arithmetic

/-- Any nonempty open invariant splitting set has a point at which
both branches split. Otherwise splitting at one branch would force
splitting at its parent, and discarding any prefix would leave a split. -/
theorem split_pair (v : ¬ Transitive) : ∃ x, pair Split x := by
  apply Classical.byContradiction
  intro no
  have parent (b : Bool) (x : X) (a : Split (cons b x)) : Split x := by
    obtain ⟨n,h⟩ := split_open.prepend b _ a
    have miss (y : X) (e : Near n x y) : ¬ Split (cons (!b) y) := by
      intro d
      have u := h _ e
      cases b
      · exact no ⟨y,u,d⟩
      · exact no ⟨y,d,u⟩
    have u : clear Split (cons b x) := by
      obtain ⟨j,p⟩ := split_open _ a
      exact ⟨j,fun y k => ⟨fun _ => a,fun _ => p y k⟩⟩
    have w : clear Split (cons (!b) x) := by
      refine ⟨n+1,fun y e => ⟨fun p => ?_,fun p => False.elim (miss x (Near.refl _ _) p)⟩⟩
      have q : (!b) = y.val 0 := e 0 (by omega)
      have k := miss (tail y) (Near.tail e)
      rw [q,cons_tail] at k
      exact False.elim (k p)
    apply split_of_clear split_open split_invariant
    · cases b <;> first | exact ⟨u,w⟩ | exact ⟨w,u⟩
    · intro same
      apply miss x (Near.refl _ _)
      cases b
      · exact same.mp a
      · exact same.mpr a
  have everywhere (n : Nat) (x : X) (h : ∀ y, Near n x y → Split y) : ∀ y, Split y := by
    induction n generalizing x with
    | zero => exact fun y => h y (fun _ hi => by omega)
    | succ n ih =>
      apply ih (tail x)
      intro y e
      apply parent (x.val 0)
      apply h
      simpa only [cons_tail] using Near.cons (x.val 0) e
  apply v
  apply transitive_of_no_split
  intro x dx
  obtain ⟨n,h⟩ := split_open _ dx
  exact no ⟨zero,everywhere n x h _,everywhere n x h _⟩

def parity (x : X) : Nat → Bool
  | 0 => false
  | t+1 => parity x t ^^ !(steps x t).val 0

def OddZeros : Prop :=
  ∀ n (x : X), ∃ y t, Near n x y ∧ Near n x (steps y t) ∧ parity y t = true

theorem odd_zeros_suffice (h : OddZeros) : Transitive := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,p⟩ := split_pair bad
  obtain ⟨m,y,dy⟩ := together p
  obtain ⟨q,s,l,a⟩ := (orientation m).diff
  have step (u : X) (du : pair (apart m) u) :
      (q (next u) ^^ q u) = !(u.val 0) := by
    rw [a _ du]
    unfold derivative key
    cases u.val 0 <;> rfl
  obtain ⟨n,b⟩ := l _ dy
  obtain ⟨z,t,u,v,r⟩ := h n y
  have sum (i : Nat) : (q (steps z i) ^^ q z) = parity z i := by
    induction i with
    | zero => exact Bool.xor_self _
    | succ i ih =>
      rw [steps,parity,← ih,← step _ (s.steps (b z u).1 i)]
      exact (show ∀ a b c : Bool, (a ^^ c) = ((b ^^ c) ^^ (a ^^ b)) by decide) _ _ _
  rw [← sum,(b _ v).2,(b _ u).2,Bool.xor_self] at r
  contradiction

theorem second_difference (x : X) (a b : Tape) (d : (a 0 ^^ b 0) = true) (t : Nat) :
    (scan (path x t) a 1 ^^ scan (path x t) b 1) = (a 1 ^^ b 1 ^^ parity x t) := by
  induction t with
  | zero => simp [path,scan,parity]
  | succ t ih =>
    have diff : (scan (path x t) a 0 ^^ scan (path x t) b 0) = true :=
      (packet _ a b 0 (fun _ hi => by omega)).trans d
    rw [path_add x t 1,scan_append,scan_append,parity,← Bool.xor_assoc,← ih]
    let u := scan (path x t) a
    let v := scan (path x t) b
    let c := (steps x t).val 0
    change ((u 1 ^^ (u 0 || c)) ^^ (v 1 ^^ (v 0 || c))) = ((u 1 ^^ v 1) ^^ !c)
    exact (show ∀ a b c d e : Bool, (a ^^ b) = true →
      ((c ^^ (a || e)) ^^ (d ^^ (b || e))) = ((c ^^ d) ^^ !e) by decide) _ _ _ _ _ diff

theorem odd_zeros (tr : Transitive) : OddZeros := by
  intro n x
  let T : Domain := fun y => Near n x y
  have o : IsOpen T := fun _ e => ⟨n,fun _ q => Near.trans e q⟩
  obtain ⟨y,d,p⟩ := dense_actions tr o (x:=x) (Near.refl _ _) 2 n x
  obtain ⟨t,k,v⟩ := p [(false,false)]
  let a : Tape := fun _ => false
  let b : Tape := fun i => decide (i=0)
  have eq := second_difference y a b rfl t
  rw [v a 1 (by decide),v b 1 (by decide)] at eq
  refine ⟨y,t,d,k,?_⟩
  change true = (false ^^ parity y t) at eq
  simpa using eq.symm

theorem odd_zeros_iff : OddZeros ↔ Physical :=
  (show OddZeros ↔ Transitive from ⟨odd_zeros_suffice,odd_zeros⟩).trans physical_iff.symm

end Rule30.Transit.Cuts
