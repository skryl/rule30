import Rule30.SwitchCarry

/-!
A change made on *any* scheduled return has the same effect through
the entire requested finite range. The next observation may itself
be delayed by any multiple of that range's period. Both experiments
use the original right-moving storage coordinates.
-/
namespace Rule30.Switch
open Diagonal.Packets
open Ground (right)
open Mini.Contact (quiet)

def delay (lim s : Nat) := 2^(25+24*lim)*s

def Above (r q : Row) (lo : Int) := ∀ j≥lo, r j=q j

variable {r q : Row} {lo i : Int} {p : Program} {k lim : Nat}

theorem Above.forward (h : Above r q lo) (t : Nat) :
    Above (right r t) (right q t) lo := by
  intro j hj
  exact Spatial.cone (fun _ _ => h _ (by omega))

theorem Above.effect {c : Card} {x : Bool} (h : Above r q lo)
    (le : lo≤i-24) (e : Effect q i c x) : Effect r i c x := by
  exact ⟨(h _ (by omega)).trans e.input,(h _ (by omega)).trans e.oldLow,
    (h _ (by omega)).trans e.oldHigh,(h.forward _ _ (by omega)).trans e.low,
    (h.forward _ _ (by omega)).trans e.high,(h.forward _ _ (by omega)).trans e.sideBit,
    (h.forward _ _ (by omega)).trans e.oldResult,(h.forward _ _ (by omega)).trans e.rewrite,
    (h.forward _ _ (by omega)).trans e.next⟩

theorem replay (h : ∀ i>0, r i=false) (lim s t : Nat) :
    Above (right r (delay lim s+t)) (right r t) (ray lim-24) := by
  intro j hj
  exact Mini.Contact.returns h (n:=25+24*lim) (by unfold ray at hj;omega) _ _

theorem scheduled (p : Program) (x : Bool) (s : Nat) (le : k≤lim) :
    Effect (right (row p x) (delay lim s+16*k)) (ray k) (p k) (eval p x k) :=
  (replay (blank p x) lim s (16*k)).effect (by unfold ray;omega) (execute p x k)

/-- The substituted site is the low bit just after its second write. -/
def trial (p : Program) (x : Bool) (k lim s : Nat) (u : Bool) :=
  Forward.put (right (row p x) (delay lim s+(16*k+12))) (ray k-18) u

theorem trial_blank (p : Program) (x : Bool) (k lim s : Nat) (u : Bool) :
    ∀ i>0, trial p x k lim s u i=false := by
  intro i hi
  rw [trial,Forward.put,if_neg (by unfold ray;omega)]
  exact quiet (blank _ _) _ _ hi

theorem trial_same (x : Bool) (h : Carries (p k)) (le : k≤lim) (s : Nat) :
    trial p x k lim s (value p x k)=right (row p x) (delay lim s+(16*k+12)) := by
  funext j
  rw [trial,Forward.put]
  split
  · rename_i e
    rw [e,replay (blank p x) lim s (16*k+12) _ (by unfold ray;omega),second_write _ _ _ h]
  rfl

theorem comparison (p : Program) (x : Bool) (k lim s m t : Nat) (u : Bool) :
    Above (right (trial p x k lim s u) (delay lim m+t)) (right (post p x k u) t)
      (ray lim-24) := by
  have e : Above (trial p x k lim s u) (post p x k u) (ray lim-24) := by
    intro j hj
    rw [trial,post,rewire,middle,← Ground.add,show 16*k+11+1=16*k+12 by omega,
      Forward.put,Forward.put,replay (blank p x) lim s _ _ hj]
  intro j hj
  exact (replay (trial_blank p x k lim s u) lim m t j hj).trans (e.forward t j hj)

theorem across (h : Trail p k) (x u : Bool) (s m n : Nat) (le : k+n≤lim) :
    right (trial p x k lim s u) (delay lim m+16*n) (ray (k+n)-18)=
      (value p x (k+n) ^^ (u ^^ value p x k)) :=
  (comparison _ _ _ _ _ _ _ _ _ (by unfold ray;omega)).trans (propagates h x u n)

theorem triggered (h : Trail p k) (x u : Bool) (s m n : Nat) (le : k+1+n≤lim) :
    Effect (right (trial p x k lim s u) (delay lim m+(4+16*n))) (ray (k+1+n))
      (p (k+1+n)) (eval p x (k+1+n) ^^ (u ^^ value p x k)) :=
  (comparison _ _ _ _ _ _ _ _).effect (by unfold ray;omega) (later_effects h x u n)

end Rule30.Switch
