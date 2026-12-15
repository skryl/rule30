import Rule30.ForwardLoomSignal

/-!
Counting earlier active relays on the primary front suffices modulo the
finite program. There is no need to store a program counter on each ray.
The whole current archiving burst has been determined before the next
header could reach the same segment.
-/
namespace Rule30.ForwardLoom
open Rotor.Front.Pair.Compass
open CTS (Program Config)
open Pulse (Word)
open Queue (launch)
open ForwardWave (station period flags arrive install Begin)
open ForwardWeave (Post)

namespace Relay

variable {p : Program} {w : Word} {r v : Relay p w} {n k : Nat}

theorem Active.phase (g : Active n r) : r.phase.val=n%p.size := by
  induction g with
  | first a => rw [a.2,Nat.zero_mod]
  | next _ h ih => rw [h.phase,slot];simp only [ih,Nat.mod_add_mod]

theorem Active.order (g : Active n r) (a : Active k v) :
    r.post.rank<v.post.rank ↔ n<k := by
  constructor
  · intro h
    by_cases z : k<n
    · have := (a.later g z).2;omega
    by_cases z : k=n
    · subst k
      obtain rfl := g.unique a
      omega
    omega
  exact fun e => (g.later a e).2

/-- Every actual visit at a later rank uses a fresh emission that passes
all earlier activated relays. Their stored choices have all been made by
then. Each relay increments the slot carried on the front once. -/
theorem Active.before (g : Active n r) (a : Active k v) (e : n<k) (j : Nat) :
    ∃ t, 0<t ∧ r.post.time t=v.post.time j ∧ r.post.hit t=false ∧
      tick p (r.post.time 0) (station p r.post.rank) n<
        tick p (v.post.time j) (station p r.post.rank) 0 := by
  have y := (g.order a).mpr e
  have l : r.post.time 0<v.post.time j := by
    cases a with
    | first => omega
    | @next u v k b c =>
      have z : r.post.time 0<u.post.time 1 := by
        by_cases m : n=k
        · subst k
          obtain rfl := g.unique b
          exact r.post.ordered (by decide)
        exact Nat.lt_trans (r.post.ordered (by decide)) (g.later b (by omega)).1
      rw [c.carrier.contact] at z
      by_cases t : j=0
      · rw [t];exact z
      exact Nat.lt_trans z (v.post.ordered (by omega))
  have f := v.post.reached j
  have d := ForwardWave.deeper p y
  have b : arrive p w r.post.rank (v.post.time j) :=
    fun _ h u => f _ h (Nat.lt_trans u d)
  obtain ⟨t,m⟩ := r.post.full (by omega) b
  have h := g.reads.choose_spec
  refine ⟨t,?_,m,by rw [Post.hit,m];exact f _ (ForwardWave.reaches p _) d,?_⟩
  · by_cases z : t=0
    · rw [z] at m;omega
    omega
  exact separate (r.post.reached 0) b l (Nat.le_trans h.prior
    (Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (positive p)))) _

/-- Reusing a segment cannot put a second active burst on any ray
before the first one has drained, even for pulses that stop short of
the next installed receiver. -/
theorem Active.clear (g : Active n r) {s t i d : Nat} (a : s<t)
    (y : arrive p w r.post.rank s) (x : arrive p w r.post.rank t)
    (z : ¬ quiet r.output d) :
    tick p s i d<tick p t i 0 :=
  separate y x a (Nat.le_of_not_lt fun u => z (g.reads.choose_spec.fits d u)) _

/-- At most k distinct active relays, numbered 0 through k−1, can be
present before Queue age 2^k. This counts the activations, not the
larger collection of individual cells under the westbound pulses. -/
theorem Active.sparse (g : Active n r) (e : launch 0 w+r.post.time 0<2^k) : n<k := by
  have z := ForwardWave.arrives.mp (r.post.reached 0)
  have l := r.post.positive
  have t := Nat.le_of_dvd (by omega : 0<launch 0 w+r.post.time 0) z
  have h := g.reads.choose_spec.prior
  by_cases u : k≤n
  · have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : k≤r.post.rank)
    omega
  omega

end Relay

end Rule30.ForwardLoom
