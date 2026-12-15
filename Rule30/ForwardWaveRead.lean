import Rule30.ForwardWaveLiteral

/-!
One activation command follows a westward 01 strip to its first collision.
At the next arrival, the tint from that same strip selects a relay action.
A zero forwards the command at the fifth arrival, a one or end immediately.
-/
namespace Rule30.ForwardWave
open Rotor.Front.Pair.Compass
open Queue (launch)
open CTS (Program)
open Pulse (Word)
open ForwardBounce (AtLevel)

def First (p : Program) (w : Word) (j s t : Nat) :=
  s<t ∧ arrive p w j t ∧ ∀ u, s<u → u<t → ¬ arrive p w j u

inductive Wait (p : Program) (w : Word) (j : Nat) : Nat → Nat → Nat → Prop
  | done {s} : Wait p w j s 0 s
  | move {s n t u} : First p w j s t → Wait p w j t n u → Wait p w j s (n+1) u

def decode (h : Nat) : Option Bool :=
  if h=0 then some true else if h=1 then some false else none

def Action (p : Program) (w : Word) (j s : Nat) (v : Option Bool) (t : Nat) :=
  install p w j s ∧ ∃ u, First p w j s u ∧
    v=decode (tint p w u (station p j)) ∧
    (if v=some false then Wait p w j u 4 t else t=u)

def Hop (p : Program) (w : Word) (s : Nat) (v : Option Bool) (t : Nat) :=
  ∃ j, Action p w j s v t

variable {p : Program} {w : Word} {s i j k n t a b u : Nat} {v y : Option Bool}

theorem First.unique (h : First p w j s t) (g : First p w j s u) : t=u := by
  by_cases e : t<u
  · exact False.elim (g.2.2 _ h.1 e h.2.1)
  by_cases e : u<t
  · exact False.elim (h.2.2 _ g.1 e g.2.1)
  omega

theorem Wait.unique (h : Wait p w j s n t) (g : Wait p w j s n u) : t=u := by
  induction h with
  | done => cases g;rfl
  | move h _ ih =>
    cases g with
    | move g q =>
      obtain rfl := h.unique g
      exact ih q

theorem Hop.unique (h : Hop p w s v t) (g : Hop p w s y u) : v=y ∧ t=u := by
  obtain ⟨j,d,_,f,rfl,q⟩ := h
  obtain ⟨k,e,_,l,rfl,r⟩ := g
  obtain rfl := contactUnique d e
  obtain rfl := f.unique l
  exact ⟨rfl,by split at q <;> rename_i z <;>
    first | rw [if_pos z] at r; exact q.unique r | rw [if_neg z] at r; exact q.trans r.symm⟩

theorem meet (h : arrive p w j s) : First p w j s (s+2^j) := by
  have z := arrives.mp h
  refine ⟨by have := Nat.two_pow_pos j;omega,arrives.mpr ?_,?_⟩
  · rw [←Nat.add_assoc]
    exact Nat.dvd_add z (Nat.dvd_refl _)
  intro k lo hi v
  have u := arrives.mp v
  rw [show launch 0 w+k=(launch 0 w+s)+(k-s) by omega] at u
  have := Nat.le_of_dvd (by omega : 0<k-s) ((Nat.dvd_add_iff_right z).mpr u)
  omega

theorem many (h : arrive p w j s) (n : Nat) : Wait p w j s n (s+2^j*n) := by
  induction n generalizing s with
  | zero => simpa using (Wait.done (p:=p) (w:=w) (j:=j) (s:=s))
  | succ n ih =>
    rw [Nat.mul_succ,show s+(2^j*n+2^j)=s+2^j+2^j*n by omega]
    exact .move (meet h) (ih (meet h).2.1)

def turns (v : Option Bool) : Nat := if v=some false then 5 else 1

theorem action (h : install p w j s) (e : v=decode (j%3)) :
    Action p w j s v (s+2^j*turns v) := by
  refine ⟨h,_,meet h.1,by rw [color h (Nat.le_refl _)];exact e,?_⟩
  unfold turns
  split
  · rw [show s+2^j*5=s+2^j+2^j*4 by omega]
    exact many (meet h.1).2.1 _
  rw [Nat.mul_one]

theorem Action.result (a : Action p w j s v t) :
    v=decode (j%3) ∧ t=s+2^j*turns v := by
  have e : Hop p w s v t := ⟨j,a⟩
  obtain ⟨g,m⟩ := e.unique ⟨j,action a.1 rfl⟩
  exact ⟨g,by rw [g,m]⟩

theorem Action.relay (a : Action p w j s v t) :
    s<t ∧ ∃ k, j<k ∧ install p w k t := by
  have u := Nat.two_pow_pos j
  rw [a.result.2]
  unfold turns
  split
  · exact ⟨by omega,next a.1 2⟩
  exact ⟨by omega,next a.1 0⟩

/-- The activation leaves its old site on a genuine live 01 passage.
The new site is the first departure farther west along that same strip. -/
theorem Action.pass (a : Action p w j s v t) :
    arrive p w j t ∧ flags p w t (station p j)=false := by
  obtain ⟨_,k,u,c⟩ := a.relay
  exact ⟨fun i d e => c.1 i d (Nat.lt_trans e (deeper p u)),
    c.1 _ (reaches p j) (deeper p u)⟩

end Rule30.ForwardWave
