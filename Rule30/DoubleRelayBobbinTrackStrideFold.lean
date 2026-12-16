import Rule30.DoubleRelayBobbinTrackStrideFixed

/-! The sampled sequence survives insertion of arbitrarily many discarded bits. Real raw command dates shift by exactly forty per added record. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Stride
open HiddenTile.Ivy.Fifo (Word)
open Weave (State)
open Timing (ones mass)
set_option Elab.async false
variable {P w : Word} {s : State} {j k n : Nat}

variable {u : Word} {r : Nat}

/-- Keep every power-of-two-th bit, starting with the first.
Nothing is required of the other bits. -/
structure Expansion (w u : Word) (r : Nat) : Prop where
  width : w.length=2^r*u.length
  value : ∀i,u[i]?=w[2^r*i]?
  positive : 0<u.length

private theorem free (P : Word) (e : w.length=2^r*n) : tally P (false,w) r=0 := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at e
    obtain ⟨v,g,_,_⟩ := down P w r (2*n) e
    rw [tally,g,ih e]
    rfl

theorem folded (h : 0<P.length) (a : Expansion w u r) :
    ∃t, t+40*u.length=40*w.length ∧
    iterateSource CTS.next (boundary P w) t = boundary P u := by
  obtain ⟨v,g,_,f⟩ := down P w r u.length a.width
  have q : v=u := List.ext_getElem? (fun i => (f i).trans (a.value i).symm)
  subst v
  refine ⟨Weave.clock (machine P).compile (false,w) r,?_,?_⟩
  · have v := conservation h (false,w) r
    rw [free P a.width,g] at v
    simp [reserve,mass] at v
    omega
  rw [boundary,Weave.Machine.reached,g];rfl

theorem lifted (h : 0<P.length) (a : Expansion w u r) (i b : Nat) :
    High (boundary P w) (date P w i+b) ↔ High (boundary P u) (date P u i+b) := by
  obtain ⟨t,d,e⟩ := folded h a
  have p := a.positive
  rw [High,show date P w i+b=t+(date P u i+b) by unfold date candidate;omega,Code.plus,e]
  exact Iff.rfl

theorem retained (h : 0<P.length) (a : Expansion w u r) (i : Nat) :
    Triple (boundary P w) (date P w i) ↔ Triple (boundary P u) (date P u i) := by
  rw [Triple,Triple,lifted h a i 10,lifted h a i 20]
  exact and_congr (lifted h a i 0) Iff.rfl

theorem expandedEnd (h : 0<P.length) (a : Expansion w u r) (f : Ends (boundary P u) k) (l : 0<k) :
    Ends (boundary P w) (40*(w.length-u.length)+k) := by
  obtain ⟨t,d,e⟩ := folded h a
  rw [show 40*(w.length-u.length)=t by omega]
  exact f.earlier e l

end Rule30.DoubleRelay.Bobbin.Track.Stride
