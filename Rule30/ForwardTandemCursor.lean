import Rule30.ForwardTandemWalk

/-!
A cursor has a strobe position and a ray marking the last first
one. The ray stays fixed throughout a chase. At a successful
strobe it slides left on that same row to the newly exposed one.
-/
namespace Rule30.ForwardTandem

structure Cursor where
  time : Nat
  ray : Int

def High (x : Row) (r : Int) :=
  r< -2 ∧ x r=true ∧ ∀ i, r<i → i< -2 → x i=false

inductive Find (x : Row) : Int → Int → Prop
  | found {i} : x i=true → Find x i i
  | step {i j} : x i=false → Find x (i-1) j → Find x i j

variable {x : Row} {i j k : Int}

theorem Find.bounds (h : Find x i j) : j≤i ∧ x j=true := by
  induction h with
  | found p => exact ⟨Int.le_refl _,p⟩
  | step _ _ ih => exact ⟨by omega,ih.2⟩

theorem Find.unique (h : Find x i j) (u : Find x i k) : j=k := by
  induction h with
  | found a => cases u <;> simp_all
  | step a _ ih =>
    cases u with
    | found b => rw [b] at a;contradiction
    | step _ b => exact ih b

theorem High.unique (h : High x i) (g : High x j) : i=j := by
  by_cases e : i<j
  · have := h.2.2 j e g.1
    rw [g.2.1] at this;contradiction
  by_cases f : j<i
  · have := g.2.2 i f h.1
    rw [h.2.1] at this;contradiction
  omega

theorem High.find (h : High x j) (a : j≤i) (b : i< -2) : Find x i j := by
  induction n : (i-j).toNat generalizing i with
  | zero =>
    rw [show i=j by omega]
    exact .found h.2.1
  | succ n ih =>
    exact .step (h.2.2 _ (by omega) b) (ih (by omega) (by omega) (by omega))

def Link (L : Film) (r : Rate) (a : Cursor) (t : Nat) (b : Cursor) (u h : Nat) : Prop :=
  ∃ i : Fin 28,
    Chase L a.ray r ⟨a.time,t,0⟩ ⟨b.time,u,i⟩ ∧
    Find (L b.time) a.ray b.ray ∧ h=i.val%7

def Hop (L : Film) (a b : Cursor) (h : Nat) := Link L none a 0 b 0 h

variable {L : Film} {r : Rate} {a b c : Cursor} {t u v h g : Nat}

theorem Link.unique (l : Link L r a t b u h) (m : Link L r a t c v g) :
    b=c ∧ u=v ∧ h=g := by
  obtain ⟨i,f,s,rfl⟩ := l
  obtain ⟨j,w,z,rfl⟩ := m
  cases b;cases c
  obtain ⟨rfl,rfl,rfl⟩ := Place.mk.inj (f.unique w)
  exact ⟨Cursor.mk.injEq _ _ _ _ |>.mpr ⟨rfl,s.unique z⟩,rfl,rfl⟩

theorem Link.forward (l : Link L r a t b u h) (e : a.ray< -2) :
    a.time<b.time ∧ b.ray<a.ray ∧ t≤u ∧ u-t≤b.time-a.time ∧ h<7 := by
  obtain ⟨i,f,s,rfl⟩ := l
  have z := f.later
  have m := s.bounds
  have n : b.ray≠a.ray := by
    intro q
    have y := (clear _ _).mp z.2.2.2 b.ray (by omega) (by omega)
    change L b.time b.ray=false at y
    rw [m.2] at y;contradiction
  exact ⟨z.1,by omega,z.2.1,z.2.2.1,Nat.mod_lt _ (by decide)⟩

theorem Hop.unique (l : Hop L a b h) (m : Hop L a c g) : b=c ∧ h=g :=
  ⟨(Link.unique l m).1,(Link.unique l m).2.2⟩

end Rule30.ForwardTandem
