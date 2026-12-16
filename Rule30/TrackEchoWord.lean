import Rule30.TrackLandingReceiver

namespace Rule30.TrackEcho
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.B75
open ForwardLoom.B75.Diagonal (scan stutter mode)
open TrackChime.Trio (State)
open TrackChime.Beat (Kind kind)
open TrackChime (next value adjust)
open TrackTriplet (stream arrival)
set_option Elab.async false

variable {P w : Word} {i j k d a b c n m : Nat} {H : Prop}
variable {u v : Nat → Bool} {p q : Nat → Nat}

/-- The receiver ignores extra copies within a run of identical
phases. An unrelated high resets the partial match. -/
def top (u : Nat → Bool) (p : Nat → Nat) (a : Nat) :=
  u a=true ∧ p a=26
def low (u : Nat → Bool) (p : Nat → Nat) (a : Nat) :=
  u a=true ∧ p a=23
def clear (u : Nat → Bool) (p : Nat → Nat) (a b : Nat) :=
  ∀i,a<i → i<b → u i=true → p i=26 ∨ p i=23
def first (u : Nat → Bool) (p : Nat → Nat) (n : Nat) :=
  ∃a,a<n ∧ top u p a ∧ clear u p a n
def second (u : Nat → Bool) (p : Nat → Nat) (n : Nat) :=
  ∃a b,a<b ∧ b<n ∧ top u p a ∧ low u p b ∧ clear u p a n
def matchWord (u : Nat → Bool) (p : Nat → Nat) :=
  ∃c,second u p c ∧ top u p c

/-- Any positive number of copies for each authentic source high.
Only order, phase and coverage are constrained. -/
structure Copies (u : Nat → Bool) (p : Nat → Nat) (v : Nat → Bool) (q : Nat → Nat)
    (f : Nat → Nat → Prop) : Prop where
  total : ∀i,u i=true → ∃j,f i j
  only : ∀j,v j=true → ∃i,f i j
  agree : ∀{i j},f i j → u i=true ∧ v j=true ∧ p i=q j
  order : ∀{i j a b},f i a → f j b → i<j → a<b

variable {f : Nat → Nat → Prop}

theorem Copies.reflect (g : Copies u p v q f)
    (r : f i a) (s : f j b) (l : a<b) : i≤j := by
  apply Nat.le_of_not_lt
  intro h
  have := g.order s r (by omega)
  omega

theorem Copies.source (g : Copies u p v q f) (z : matchWord v q) :
    matchWord u p := by
  obtain ⟨c,⟨a,b,l,m,t,r,y⟩,e⟩ := z
  obtain ⟨i,x⟩ := g.only a t.1
  obtain ⟨j,d⟩ := g.only b r.1
  obtain ⟨k,w⟩ := g.only c e.1
  obtain ⟨hi,_,pi⟩ := g.agree x
  obtain ⟨hj,_,pj⟩ := g.agree d
  obtain ⟨hk,_,pk⟩ := g.agree w
  rw [t.2] at pi
  rw [r.2] at pj
  rw [e.2] at pk
  have uij : i<j := by
    have := g.reflect x d l
    by_cases h : i=j
    · subst j;omega
    omega
  have ujk : j<k := by
    have := g.reflect d w m
    by_cases h : j=k
    · subst k;omega
    omega
  refine ⟨k,⟨i,j,uij,ujk,⟨hi,pi⟩,⟨hj,pj⟩,?_⟩,hk,pk⟩
  intro n lo up t
  obtain ⟨h,s⟩ := g.total n t
  rw [(g.agree s).2.2]
  exact y _ (g.order x s lo) (g.order s w up) (g.agree s).2.1

theorem Copies.target (g : Copies u p v q f) (z : matchWord u p) :
    matchWord v q := by
  obtain ⟨k,⟨i,j,l,m,t,r,y⟩,e⟩ := z
  obtain ⟨a,x⟩ := g.total i t.1
  obtain ⟨b,d⟩ := g.total j r.1
  obtain ⟨c,w⟩ := g.total k e.1
  obtain ⟨_,hi,pi⟩ := g.agree x
  obtain ⟨_,hj,pj⟩ := g.agree d
  obtain ⟨_,hk,pk⟩ := g.agree w
  refine ⟨c,⟨a,b,g.order x d l,g.order d w m,⟨hi,pi.symm.trans t.2⟩,
    ⟨hj,pj.symm.trans r.2⟩,?_⟩,hk,pk.symm.trans e.2⟩
  intro h lo up z
  obtain ⟨n,s⟩ := g.only h z
  rw [←(g.agree s).2.2]
  have := g.reflect x s lo
  have := g.reflect s w up
  by_cases f : n=i
  · rw [f];exact .inl t.2
  by_cases b : n=k
  · rw [b];exact .inl e.2
  exact y _ (by omega) (by omega) (g.agree s).1

end Rule30.TrackEcho
