import Rule30.TrackPointerSignal

namespace Rule30.TrackPointer
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

/-- The finite controller stores the remaining round trips, initialized
from the current cyclic rule. Every trip reverses at the same mirror.
The last outbound particle erases the mirror on reflection. -/
inductive Repeat (x : Nat) : Nat → Nat → Nat → Prop where
  | done {n : Nat} : Repeat x 0 n n
  | more {a t n d : Nat} (east : t=a+x) (west : Repeat x d (t+x) n) :
      Repeat x (d+1) a n

variable {r s t x c d n a k m : Nat}

theorem Repeat.exact (q : Repeat x d a n) : n=a+x*(2*d) := by
  induction q with
  | done => simp
  | more e _ ih => rw [Nat.mul_succ,Nat.mul_add,Nat.mul_two];omega

theorem roundTrips (x d a : Nat) : Repeat x d a (a+x*(2*d)) := by
  induction d generalizing a with
  | zero => simpa using (Repeat.done (x:=x) (n:=a))
  | succ d ih =>
    apply Repeat.more rfl
    rw [Nat.mul_succ,Nat.mul_add,Nat.mul_two,
      show a+(x*(2*d)+(x+x))=a+x+x+x*(2*d) by omega]
    exact ih _

/-- Only two record pulses are used. An early first pulse may be sent
on the first hit itself. Otherwise both emissions follow the decision.
The output n is the arrival at the origin of the final reflected particle. -/
def Timer (p : Nat → Int) (d a c n : Nat) :=
  ∃r s t x k,First (Record p) a r ∧ (r=a ∨ c≤r) ∧
    First (Record p) (r+1) s ∧ c<s ∧ Meet r s t x ∧ Visit c t x k ∧ Repeat x d k n

variable {p : Nat → Int}

theorem Timer.unique (g : Timer p d a c n) (h : Timer p d a c m) : n=m := by
  obtain ⟨r,s,t,x,k,v,_,w,_,j,l,e⟩ := g
  obtain ⟨r',s',t',x',k',v',_,w',_,j',l',e'⟩ := h
  have := v.unique v'
  subst r'
  have := w.unique w'
  subst s'
  obtain ⟨rfl,rfl⟩ := j.unique j'
  have := l.unique l'
  subst k'
  exact e.exact.trans e'.exact.symm

theorem Timer.order (g : Timer p d a c n) :
    ∃r s,First (Record p) a r ∧ First (Record p) (r+1) s ∧ c<s ∧ s<n := by
  obtain ⟨r,s,t,x,k,v,_,w,z,j,⟨i,_,u,b⟩,e⟩ := g
  obtain ⟨y,f⟩ := j.unique (junction w.1)
  have := e.exact
  have := w.1
  refine ⟨r,s,v,w,z,by omega⟩

end Rule30.TrackPointer
