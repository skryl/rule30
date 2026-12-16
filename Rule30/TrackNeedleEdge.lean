import Rule30.TrackBeaconTwo

namespace Rule30.TrackNeedle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000

/-- The first discrepancy with 11, looking west from the rightmost one. -/
def Edge (x : Row) (a : Int) : Prop :=
  ∃d,x d=true ∧ (∀i>d,x i=false) ∧ Rightmost x (fun i => TrackBeacon.pair (i-d)) a

theorem unique {x : Row} {a b : Int} (p : Edge x a) (q : Edge x b) : a=b := by
  obtain ⟨d,u,v,w⟩ := p
  obtain ⟨e,f,g,h⟩ := q
  have r : d=e := by
    rcases Int.lt_trichotomy d e with z|z|z
    · have := v _ z;rw [f] at this;cases this
    · exact z
    have := g _ z;rw [u] at this;cases this
  subst e
  rcases Int.lt_trichotomy a b with z|z|z
  · exact False.elim (h.1 (w.2 _ z))
  · exact z
  exact False.elim (w.1 (h.2 _ z))

def level (s : Nat) := Gray.index (s-1)
def index (s : Nat) := TrackBeacon.clock.tap (level s)

theorem odd (s : Nat) (p : 0<s) : ∃m,s=2^(level s)*(2*m+1) := by
  obtain ⟨m,z⟩ := Gray.boundary (s-1)
  rw [Nat.sub_add_cancel p] at z
  exact ⟨m,z⟩

theorem atOdd (r m : Nat) :
    Rightmost (TrackBeacon.clock.row (2^r*(2*m+1))) TrackBeacon.pair (TrackBeacon.clock.tap r) := by
  have z := TrackBeacon.clock.stride 0 r (2*m+1)
  rw [Nat.zero_add,TrackBeacon.clock.zero,decide_eq_true (by omega),Bool.xor_true] at z
  constructor
  · rw [z]
    change (!TrackBeacon.pair _)≠TrackBeacon.pair _
    cases TrackBeacon.pair (TrackBeacon.clock.tap r) <;> decide
  intro i l
  have h := TrackBeacon.clock.periodic 0 r (2*m+1) _ l
  rw [Nat.zero_add,TrackBeacon.clock.zero] at h
  exact h

theorem atIndex (s : Nat) (p : 0<s) :
    Rightmost (TrackBeacon.clock.row s) TrackBeacon.pair (index s) := by
  obtain ⟨m,z⟩ := odd s p
  conv => arg 1;arg 2;rw [z]
  exact atOdd _ _

theorem below (s r : Nat) (p : 0<s) :
    index s≤TrackBeacon.clock.tap r ↔ 2^r∣s := by
  rw [←TrackBeacon.clock.period 0 s r,TrackBeacon.clock.band,
    Nat.zero_add,TrackBeacon.clock.zero]
  have a := atIndex _ p
  constructor
  · exact fun l i h _ => a.2 _ (by omega)
  intro h
  apply Classical.byContradiction;intro e
  exact a.1 (h _ (by omega) (by unfold index Queue.Fast.Clock.tap;omega))

theorem location (r m : Nat) : index (2^r*(2*m+1))=TrackBeacon.clock.tap r := by
  have g := atIndex (2^r*(2*m+1)) (Nat.mul_pos (Nat.two_pow_pos _) (by omega))
  have h := atOdd r m
  rcases Int.lt_trichotomy (index (2^r*(2*m+1))) (TrackBeacon.clock.tap r) with a|a|a
  · exact False.elim (h.1 (g.2 _ a))
  · exact a
  exact False.elim (g.1 (h.2 _ a))

theorem atPower (r : Nat) : index (2^r)=TrackBeacon.clock.tap r := by
  simpa using location r 0

end Rule30.TrackNeedle
