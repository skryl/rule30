import Rule30.Plan.PackedInput

/-!
A link tests the actual orbit by a single-site comparison of one to
three ticks. A path chains such tests. Each test starts from the ordinary
orbit at its own start time. This distinction matters because two effects
of the same disturbance can cancel farther downstream.
-/
namespace Rule30.Quad.Reach

def flip (x : Row) (j : Int) : Row := fun k => if k=j then !x k else x k

theorem single (x : Row) (j k : Int) : flip x j k ≠ x k ↔ k=j := by
  by_cases h : k=j <;> simp [flip,h]

structure Link (x : Row) (s : Nat) (a : Int) (t : Nat) (b : Int) : Prop where
  before : s<t
  duration : t≤s+3
  position : a=b ∨ a=b+1
  active : run (flip (run x s) a) (t-s) b ≠ run x t b

/-- Forward time, with no step to the right. -/
inductive Path (x : Row) (s : Nat) (a : Int) : Nat → Int → Prop
  | start : Path x s a s a
  | push {u b t c} : Path x s a u b → Link x u b t c → Path x s a t c

variable {x : Row} {s u t : Nat} {a b c : Int}

theorem Link.path (h : Link x s a t b) : Path x s a t b := .push .start h

theorem Link.delay (h : Link (run x u) s a t b) :
    Link x (u+s) a (u+t) b := by
  refine ⟨by have := h.before;omega,by have := h.duration;omega,h.position,?_⟩
  rw [run_add,run_add x u t,Nat.add_sub_add_left]
  exact h.active

theorem Path.delay (h : Path (run x u) s a t b) :
    Path x (u+s) a (u+t) b := by
  induction h with
  | start => exact .start
  | push _ l ih => exact .push ih l.delay

theorem Path.thenPath (p : Path x s a u b) (q : Path x u b t c) :
    Path x s a t c := by
  induction q with
  | start => exact p
  | push _ l ih => exact .push ih l

theorem Path.bounds (p : Path x s a t b) : s≤t ∧ b≤a ∧ a-b≤(t:Int)-s := by
  induction p with
  | start => omega
  | push _ l ih =>
    have := l.position
    have := l.before
    omega

theorem Path.visit (p : Path x s a t b) (j : Int) (lo : b≤j) (hi : j≤a) :
    ∃ u, Path x s a u j ∧ Path x u j t b := by
  induction p with
  | start =>
    have : j=a := by omega
    subst j
    exact ⟨s,.start,.start⟩
  | @push v w k r p l ih =>
    by_cases e : j=r
    · subst j
      exact ⟨k,.push p l,.start⟩
    obtain ⟨u,p',q⟩ := ih (by have := l.position;omega)
    exact ⟨u,p',.push q l⟩

def Higher (x : Row) (s t : Nat) (j : Int) := ∃ v≥s, Path x v (j+1) t j

theorem Higher.delay (h : Higher (run x u) s t a) : Higher x (u+s) (u+t) a := by
  obtain ⟨v,hv,p⟩ := h
  exact ⟨u+v,by omega,p.delay⟩

theorem Higher.continuePath (p : Higher x s u b) (l : Link x u b t b) :
    Higher x s t b := by
  obtain ⟨v,hv,q⟩ := p
  exact ⟨v,hv,.push q l⟩

end Rule30.Quad.Reach
