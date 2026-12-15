import Rule30.ForwardLoomPhaseTrace

/-! Chronological separation using only the shared part of
two upper intervals. No contact cell is required. -/
namespace Rule30.SparseTag.Tuned.Visit
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (seed)
open ForwardLoom.Duel (Layout)
open History (cut span)
open Duel (address)

structure Overlap (v w : Visit) : Prop where
  right : v.edge=w.edge
  common : ∀ i,cut v.size<i → cut w.size<i → v.ray i=w.ray i

variable {v w : Visit} {x : Row}

theorem Overlap.symm (h : Overlap v w) : Overlap w v :=
  ⟨h.right.symm,fun _ a b => (h.common _ b a).symm⟩

private theorem digits (v : Visit) :
    v.epoch+label v.size v.m v.b+ticks v.size=
      key v.size v.m+2^(address v.size)*total v.size+v.t := by
  have e := balance v.m v.n v.b
  unfold epoch size
  omega

private theorem ignore {a u t : Nat} (h : u≤t) (n : Nat) :
    (a+2^t*n)%2^u=a%2^u := by
  obtain ⟨s,h⟩ := Nat.pow_dvd_pow 2 h
  rw [h,Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem Overlap.digits (h : Overlap v w) (k : Nat)
    (a : k≤address v.size) (b : k≤address w.size) :
    label v.size v.m v.b%2^k=label w.size w.m w.b%2^k := by
  have q : v.epoch%2^k=w.epoch%2^k := by
    apply (seed program).sameResidue
    intro i hi
    have g := (seed program).decreasing (by omega : k<address v.size+1)
    have d := (seed program).decreasing (by omega : k<address w.size+1)
    exact h.common _ (by unfold cut;omega) (by unfold cut;omega)
  have e := h.right
  rw [v.placed,w.placed] at e
  have r : (v.epoch+label v.size v.m v.b+2^(address w.size)*total w.size)%2^k=
      (w.epoch+label w.size w.m w.b+2^(address v.size)*total v.size)%2^k := by
    apply congrArg (·%2^k)
    have s := v.digits
    have t := w.digits
    omega
  rw [ignore b,ignore a,←Nat.mod_add_mod _ (2^k) (label v.size v.m v.b),q,Nat.mod_add_mod] at r
  exact ForwardLoom.History.cancel (Nat.two_pow_pos _) r

theorem Overlap.length (h : Overlap v w) : v.size=w.size := by
  rcases Nat.lt_trichotomy v.size w.size with a|a|a
  · exact False.elim (longer (by unfold size Duel.size;omega) (by unfold size Duel.size;omega)
      a (h.digits (v.size+2) (by unfold address;omega) (by unfold address;omega)))
  · exact a
  exact False.elim (longer (by unfold size Duel.size;omega) (by unfold size Duel.size;omega)
    a (h.symm.digits (w.size+2) (by unfold address;omega) (by unfold address;omega)))

theorem Overlap.unique (h : Overlap v w) : v=w := by
  have l := h.length
  have z := h.digits (address v.size) (Nat.le_refl _) (by rw [l];omega)
  rw [←l] at z
  obtain ⟨f,r⟩ := operands (N:=v.size) (by unfold size Duel.size;omega)
    (by rw [l];unfold size Duel.size;omega) z
  have e := h.right
  rw [v.placed,w.placed,l,f] at e
  have t : v.t=w.t := by omega
  have n : v.n=w.n := by unfold size Duel.size at l;omega
  cases v
  cases w
  simp only at f r t n
  rw [f,r,t,n]

theorem Track.unique (a : v.Track x) (b : w.Track x) : v=w := by
  have e := a.last.unique b.last
  apply Overlap.unique
  refine ⟨e,?_⟩
  intro i l d
  rw [←a.physical i l,←b.physical i d,e]

end Rule30.SparseTag.Tuned.Visit
