import Rule30.ForwardLoomRelay
import Rule30.ForwardWeaveCell

/-!
The next event on the very same ray releases the activation.
It always reaches a fresh collision. Subsequent visits there are
covered by the same immutable appender on the previous ray.
-/
namespace Rule30.ForwardLoom
open Rotor.Front.Pair.Compass
open CTS (Program Config)
open Pulse (Word)
open Queue (launch)
open ForwardWave (station period flags arrive install Begin)
open ForwardWeave (Post)

namespace Relay
variable {p : Program} {w u : Word} {r v z : Relay p w} {q : Config p} {n : Nat}

theorem Reads.release (h : r.Reads n u q) : r.post.hit 1=false := by
  rcases h.source with e|e
  · have z := r.post.through
    rw [e.done] at z
    exact z
  rw [Post.hit,r.post.date]
  exact (e.polarity 1).2

theorem Reads.sends (h : r.Reads n u q) : ∃ v, r.Pass v := by
  obtain ⟨d,y⟩ := r.post.gate 1 h.release
  exact ⟨⟨d,r.slot,r.output,_,by rw [h.outputs];exact select.mpr rfl⟩,y,rfl,rfl⟩

theorem Pass.unique (a : r.Pass v) (d : r.Pass z) (h : r.Reads n u q) : v=z :=
  same (v.post.same (a.carrier.contact.symm.trans d.carrier.contact))
    (a.phase.trans d.phase.symm) (a.timing.trans d.timing.symm) (a.timing.trans h.outputs)

theorem Pass.fresh (a : r.Pass v) (h : r.Reads n u q) :
    Begin p w v.post.rank (v.post.time 0) := by
  have t := a.carrier.contact
  rw [r.post.date 1,Nat.mul_one] at t
  rcases h.source with e|e
  · have g : Begin p w (3*w.length+4) (v.post.time 0) := by
      refine ⟨v.post.positive,?_⟩
      rw [←t,e.rank]
      exact ForwardWave.endPower e
    rwa [ForwardWave.contactUnique v.post.first g.hit]
  have g := e.forward.2
  rw [t] at g
  rwa [ForwardWave.contactUnique v.post.first g.hit]

theorem Pass.step (a : r.Pass v) (h : r.Reads n u q) :
    v.Reads (n+1) (u++r.production) (CTS.next q) :=
  ⟨.inr (a.fresh h),fun g => a.phase.trans (h.turn g),a.timing.trans h.outputs,
    h.suffix,Nat.succ_le_of_lt (Nat.lt_of_le_of_lt h.prior a.carrier.deeper),
    Nat.le_trans h.width (Nat.mul_le_mul_right _ a.carrier.deeper)⟩

/-- The age labels are for the invariant. Every packet reaching the target
passed the source of this link, which had already made its one decision. -/
theorem Pass.delivery (a : r.Pass v) (h : r.Reads n u q) (j : Nat) (i : Nat)
    (l : station p r.post.rank<i) (b : i≤station p v.post.rank) :
    ∃ k, 0<k ∧ r.post.time k=v.post.time j ∧ r.post.hit k=false ∧
      v.x=r.output ∧ ForwardWave.enabled (flags p w (v.post.time j)) (ForwardWave.first p) i=true ∧
      tick p (r.post.time 0) (station p r.post.rank) n<
        tick p (r.post.time k) (station p r.post.rank) 0 := by
  obtain ⟨k,e,y⟩ := a.carrier.sent j
  have t : 0<k := by
    by_cases z : k=0
    · rw [z,r.post.initial] at y
      contradiction
    omega
  refine ⟨k,t,e,y,a.timing,ForwardWeave.reached (v.post.reached j)
    (Nat.le_trans (ForwardWave.reaches p _) (Nat.le_of_lt l)) b,?_⟩
  exact separate (r.post.reached 0) (r.post.reached k) (r.post.ordered t)
    (Nat.le_trans h.prior (Nat.le_trans (Nat.le_succ _)
      (Nat.le_mul_of_pos_right _ (positive p)))) _

/-- All later copies are identical on a link. Even beyond the installed
post, its burst has ended before a new routed front can catch it. -/
theorem Pass.spacing (a : r.Pass v) (h : r.Reads n u q)
    (k j i d : Nat) (e : k<j)
    (f : ¬ quiet v.x d) :
    tick p (v.post.time k) i d<tick p (v.post.time j) i 0 := by
  rw [a.timing] at f
  obtain ⟨l,y,_⟩ := a.carrier.sent k
  obtain ⟨m,z,_⟩ := a.carrier.sent j
  rw [←y,←z]
  exact separate (r.post.reached l) (r.post.reached m)
    (by rw [y,z];exact v.post.ordered e) (Nat.le_of_not_lt (fun g => f (h.fits d g))) _

/-- Activation travels exactly once. There is no mutable register to
update on the later bursts that traverse earlier activated relays. -/
inductive Active : Nat → Relay p w → Prop
  | first {r} : r.Start → Active 0 r
  | next {r v n} : Active n r → r.Pass v → Active (n+1) v

theorem after (q : Config p) (n : Nat) :
    iterateSource CTS.next q (n+1)=CTS.next (iterateSource CTS.next q n) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => exact ih (CTS.next q)

theorem Active.reads (g : Active n r) :
    ∃ u, r.Reads n u (iterateSource CTS.next (CTS.initial p w) n) := by
  induction g with
  | first a => exact ⟨_,a.reads⟩
  | @next r v n g a ih =>
    obtain ⟨u,h⟩ := ih
    rw [after]
    exact ⟨_,a.step h⟩

theorem Active.unique (a : Active n r) (g : Active n v) : r=v := by
  induction a generalizing v with
  | first a => cases g with | first g => exact a.unique g
  | next a x ih =>
    cases g with
    | next b y =>
      obtain rfl := ih b
      exact x.unique y a.reads.choose_spec

theorem active (p : Program) (w : Word) (n : Nat) : ∃ r : Relay p w, Active n r := by
  induction n with
  | zero =>
    obtain ⟨r,a⟩ := boot p w
    exact ⟨r,.first a⟩
  | succ n ih =>
    obtain ⟨r,g⟩ := ih
    obtain ⟨v,a⟩ := g.reads.choose_spec.sends
    exact ⟨v,.next g a⟩

end Relay

end Rule30.ForwardLoom
