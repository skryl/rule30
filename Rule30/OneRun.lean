import Rule30.OneControl

/-! Reference stream in the proof's master coordinates. Each position
indexes two consecutive ordinary Rule 30 rows. Physical serialization
will supply the same transitions without the absolute position. -/
namespace Rule30.One
open Plan (Target)

variable {p : Target}

def active (p : Target) (t : Nat) := decide (t%unit p.prog=0)

def advance (t : Nat) (s : State p) :=
  applyOne (active p t) (lamp p t) (4*t) s

def walk (t : Nat) (s : State p) : Nat → State p
  | 0 => s
  | n+1 => advance (t+n) (walk t s n)

def Route (t : Nat) (a : State p) (j : Nat) (b : State p) :=
  ∃ n, t+n=j ∧ walk t a n=b

def Accept (t : Nat) (a : State p) := ∃ n, (walk t a n).mode=.hit

variable {s t j : Nat} {a b c : State p}

theorem walk_add (t : Nat) (a : State p) (n m : Nat) :
    walk t a (n+m)=walk (t+n) (walk t a n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,walk,ih,walk,Nat.add_assoc t n m]

theorem Route.refl (t : Nat) (a : State p) : Route t a t a := ⟨0,rfl,rfl⟩

theorem Route.one (t : Nat) (a : State p) :
    Route t a (t+1) (advance t a) := ⟨1,rfl,rfl⟩

theorem Route.trans (h : Route s a t b) (k : Route t b j c) : Route s a j c := by
  obtain ⟨m,rfl,rfl⟩ := h
  obtain ⟨n,rfl,rfl⟩ := k
  exact ⟨m+n,(Nat.add_assoc ..).symm,walk_add ..⟩

theorem Route.le (h : Route s a t b) : s≤t := by
  obtain ⟨_,rfl,_⟩ := h
  omega

theorem Route.forward (h : Route s a t b) (k : Accept t b) : Accept s a := by
  obtain ⟨m,rfl,rfl⟩ := h
  obtain ⟨n,z⟩ := k
  exact ⟨m+n,by rw [walk_add,z]⟩

theorem stay (a : State p) (h : a.mode=.hit ∨ a.mode=.dead) (t n : Nat) :
    walk t a n=a := by
  induction n with
  | zero => rfl
  | succ n ih => rcases h with h|h <;> simp [walk,ih,advance,applyOne,h]

theorem Route.later (h : Route s a t b) (g : s<t) (e : b.mode≠.hit)
    {n : Nat} (f : (walk s a n).mode=.hit) :
    ∃ k<n, (walk t b k).mode=.hit := by
  obtain ⟨m,rfl,rfl⟩ := h
  by_cases l : m≤n
  · exact ⟨n-m,by omega,by rw [←walk_add,Nat.add_sub_of_le l,f]⟩
  rw [show m=n+(m-n) by omega,walk_add,stay _ (.inl f)] at e
  exact False.elim (e f)

theorem scan_wait (a : Code p) (d t : Nat) :
    advance t ⟨.wait a,d⟩=
      if d<lamp p t then ⟨seek a,lamp p t⟩ else ⟨.wait a,d-32⟩ := by
  rw [advance,by_gap]
  by_cases e : t%unit p.prog=0 <;> simp [active,lamp,e]

end Rule30.One
