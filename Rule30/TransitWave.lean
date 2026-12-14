import Rule30.TransitRectangle

/-!
Travelling waves supply the rectangles. A wave need only cover the
given target at every offset, and drift by a nonperiod at a single
specified power of two. The wave can therefore be verified on a
finite ring.
-/
namespace Rule30.Transit
open Arithmetic

def cut (v : Tape) (N : Nat) : X :=
  ⟨fun i => if i < N then v i else false,N,fun _ h => if_neg (Nat.not_lt.mpr h)⟩

def Wave (v : Tape) (k : Nat) : Prop :=
  ∀ i, v (i+k) = (v i ^^ (v (i+1) || v (i+2)))

theorem Wave.inside {v : Tape} {k : Nat} (w : Wave v k)
    (N t i : Nat) (h : i+2*t < N) :
    (steps (cut v N) t).val i = v (i+t*k) := by
  induction t generalizing i with
  | zero =>
    simp only [steps,cut,Nat.zero_mul,Nat.add_zero]
    rw [if_pos (by omega)]
  | succ t ih =>
    let z := steps (cut v N) t
    change (z.val i ^^ (z.val (i+1) || z.val (i+2))) = _
    unfold z
    rw [ih i (by omega),ih (i+1) (by omega),ih (i+2) (by omega),
      Nat.succ_mul, ← Nat.add_assoc i (t*k),w]
    rw [show i+1+t*k=i+t*k+1 by omega,show i+2+t*k=i+t*k+2 by omega]

/-- The time bound B may be much smaller than the spatial period.
One discrepancy after the predicted return time suffices. -/
theorem Wave.flip {v : Tape} {k : Nat} (w : Wave v k) (B : Nat)
    {n : Nat} {x : X}
    (hits : ∀ j, ∃ t, t ≤ B ∧ ∀ i, i < n → v (j+i+t*k) = x.val i)
    (move : ∃ i, v (i+2^(n+2*B)*k) ≠ v i) : Flip n x := by
  let L := n+2*B
  let P := 2^L
  obtain ⟨a,d⟩ := move
  let r := a+2*P+1
  let N := r+L
  have z : ∀ i, r+L ≤ i → (cut v N).val i = false :=
    fun _ h => if_neg (Nat.not_lt.mpr h)
  refine rectangle z ?_ ?_
  · intro e
    have h := w.inside N P a (by unfold N r;omega)
    change (steps (cut v N) (2^L)).val a = v (a+P*k) at h
    rw [e] at h
    have u : (cut v N).val a = v a := if_pos (by unfold N r;omega)
    exact d (h.symm.trans u)
  · intro j _ hj
    obtain ⟨t,lt,o⟩ := hits j
    refine ⟨t,fun i hi => ?_⟩
    rw [← drop_steps]
    change x.val i = (steps (cut v N) t).val (j+i)
    rw [w.inside N t (j+i) (by unfold N L;omega),o i hi]

/-- Direct finite-ring conditions. The test of displacement uses the
specified period p to reduce its exponent modulo p. -/
structure Ring (n : Nat) (x : X) where
  v : Tape
  k : Nat
  p : Nat
  positive : 0 < p
  periodic : ∀ j, v j = v (j%p)
  update : ∀ j, j < p → v (j+k) = (v j ^^ (v (j+1) || v (j+2)))
  hits : ∀ j, j < p → ∃ t, t < p ∧ ∀ i, i < n → v (j+i+t*k) = x.val i
  move : ∃ i, i < p ∧ v (i+(2^(n+2*p)*k)%p) ≠ v i

namespace Ring
variable {n : Nat} {x : X}

theorem add (u : Ring n x) (i j : Nat) : u.v (i+j) = u.v (i%u.p+j) := by
  rw [u.periodic (i+j),u.periodic (i%u.p+j),Nat.mod_add_mod]

theorem isWave (u : Ring n x) : Wave u.v u.k := by
  intro i
  rw [u.add i u.k,u.periodic i,u.add i 1,u.add i 2]
  exact u.update _ (Nat.mod_lt _ u.positive)

theorem flip (u : Ring n x) : Flip n x := by
  apply u.isWave.flip u.p
  · intro j
    obtain ⟨t,lt,h⟩ := u.hits _ (Nat.mod_lt j u.positive)
    refine ⟨t,by omega,fun i hi => ?_⟩
    rw [Nat.add_assoc,u.add,← Nat.add_assoc,h i hi]
  · obtain ⟨i,_,q⟩ := u.move
    refine ⟨i,?_⟩
    rwa [Nat.add_comm i,u.add,Nat.add_comm _ i]

end Ring

theorem rings_returnFlip (h : ∀ n x, Nonempty (Ring n x)) : ReturnFlip := by
  intro n x
  obtain ⟨u⟩ := h n x
  exact u.flip

theorem rings_physical (h : ∀ n x, Nonempty (Ring n x)) : Physical :=
  (rings_returnFlip h).physical

end Rule30.Transit
