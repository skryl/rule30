import Rule30.PentaTollSwiftPipe

/-! Fixed delay plus expansion nine. Shift all roots past a vacant
prefix, leaving room for arbitrarily many of them before the first
possible return. The return law itself is independent of the word. -/
namespace Rule30.Penta.Toll.Swift.Nine.Code
set_option Elab.async false
variable {α : Type} (c : Code α)

def Seed (w : List α) (j : Nat) : Prop :=
  ∃i,∃h : i<w.length,j=c.period*(w.length+i)+c.root w[i]

def seedBit (w : List α) (j : Nat) : Bool :=
  if w.length≤j/c.period then
    if h : j/c.period-w.length<w.length then
      decide (j%c.period=c.root w[j/c.period-w.length])
    else false
  else false

theorem seedBit_iff (w : List α) (j : Nat) : c.seedBit w j=true ↔ c.Seed w j := by
  constructor
  · intro h
    rw [seedBit] at h
    split at h
    · rename_i l
      split at h
      · rename_i b
        rw [decide_eq_true_eq] at h
        exact ⟨_,b,by rw [←h,Nat.add_sub_of_le l,Nat.div_add_mod]⟩
      contradiction
    contradiction
  rintro ⟨i,h,rfl⟩
  have a := (c.rootRange w[i]).2
  rw [seedBit,Nat.add_comm (c.period*_),
    Nat.add_mul_div_left _ _ c.pos,Nat.div_eq_of_lt a,Nat.zero_add,
    Nat.add_sub_cancel_left,if_pos (by omega),dif_pos h,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,decide_eq_true_eq]

structure Line (w : List α) (incoming outgoing : Nat → Bool) : Prop where
  receive : ∀j,incoming j=true ↔ c.Seed w j ∨ ∃k,outgoing k=true ∧ j=c.route 1 k

variable {c} {w : List α} {incoming outgoing : Nat → Bool}

theorem Seed.bounds {j : Nat} (s : c.Seed w j) :
    c.period*w.length≤j ∧ j<2*(c.period*w.length) := by
  obtain ⟨i,h,rfl⟩ := s
  have b := Nat.mul_le_mul_left c.period h
  rw [Nat.mul_succ] at b
  have a := (c.rootRange w[i]).2
  rw [Nat.mul_add]
  omega

theorem Line.delay (p : c.Line w incoming outgoing)
    (active : ∀k,outgoing k=true → incoming (k/3)=true)
    (j : Nat) (h : incoming j=true) : c.period*w.length≤j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    obtain s|⟨k,a,rfl⟩ := (p.receive _).mp h
    · exact s.bounds.1
    have l := c.later (n:=1) (by decide) k
    exact Nat.le_trans (ih _ l (active k a)) (Nat.le_of_lt l)

theorem Line.initial (p : c.Line w incoming outgoing)
    (active : ∀k,outgoing k=true → incoming (k/3)=true)
    (j : Nat) (l : j<c.period+9*(c.period*w.length)) :
    incoming j=true ↔ c.Seed w j := by
  rw [p.receive]
  refine or_iff_left ?_
  rintro ⟨k,h,rfl⟩
  have a := p.delay active _ (active _ h)
  unfold route at l
  omega

theorem Line.copy (p : c.Line w incoming outgoing) (k t : Nat) (l : t<3)
    (b : 3*(c.period*w.length)≤k) :
    incoming (c.period+3*k+t)=true ↔ t=c.tritAt (k/3) ∧ outgoing k=true := by
  rw [p.receive]
  constructor
  · rintro (s|⟨i,h,a⟩)
    · have := s.bounds;omega
    have := c.tritBound (i/3)
    unfold route at a
    have e : i=k := by omega
    rw [e] at a h
    exact ⟨by omega,h⟩
  rintro ⟨r,a⟩
  exact .inr ⟨k,a,by rw [route,Nat.mul_one,r]⟩

theorem Line.valid (p : c.Line w incoming outgoing)
    (active : ∀k,outgoing k=true → incoming (k/3)=true)
    (j : Nat) (hit : incoming j=true) : c.Valid j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    obtain ⟨i,h,rfl⟩|⟨k,h,rfl⟩ := (p.receive _).mp hit
    · exact (c.fromRoot w[i] _).1
    have v := ih _ (c.later (by decide) k) (active k h)
    have d := c.deliver v (i:=k%3) (by omega) 1
    rw [show 3*(k/3)+k%3=k by omega] at d
    exact d.1

theorem Line.read (p : c.Line w incoming outgoing)
    (active : ∀k,outgoing k=true → incoming (k/3)=true)
    (k : Nat) (h : outgoing k=true) : c.address (c.route 1 k)=c.target k := by
  have d := c.deliver (p.valid active _ (active k h)) (i:=k%3) (by omega) 1
  rw [show 3*(k/3)+k%3=k by omega] at d
  exact d.2

end Rule30.Penta.Toll.Swift.Nine.Code
