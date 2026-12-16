import Rule30.CompassGrowthCounterRacePairTagShiftEchoLane

/-!
The six-bit lookup uses the clock polarity, the three packet
streams, and a padding flag. A second-return packet at the next
boundary has priority. Its value is needed four samples after
the nine-tick clock window fills.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
open Payload (offer)

def filler (odd oldX oldY closedY nextY : Bool) :=
  odd && (oldY || (!closedY && !oldX && !nextY))

def padFlag (f h : Stream) (g : Nat) :=
  filler (decide (g%2=1)) (packet f (g-1)).isSome (packet h (g-1)).isSome
    (closed h g) (packet h (g+1)).isSome

def select (tilt : Bool) (x y z : Option Bool) (p : Bool) :=
  match z with
  | some v => showWord tilt (V v)
  | none =>
    match y with
    | some v => showWord tilt (U v)
    | none =>
      match x with
      | some v => C v
      | none => showWord tilt (if p then P else A)

def decode (f h k : Stream) (g : Nat) (tilt : Bool) :=
  select tilt (packet f g) (packet h g) (packet k (g+1)) (padFlag f h g)

variable {n m c g i : Nat} {b : Bool} {v : Stream}

theorem offer_some (m : Nat) (v : Stream) (s g : Nat) :
    (offer m v s g).isSome=decide (s≤g ∧ g≤s+2*m ∧ (g-s)%2=0) := by
  rw [offer];split <;> simp_all

theorem pad_gate (a : ready n m c b v) (g : Nat) :
    padFlag (lanes n m c b v 0) (lanes n m c b v 1) g=
      decide (g%2=1 ∧ ((g<2*c ∧ m<g/2 ∧ g/2+1<c) ∨ (2*c≤g ∧ g-2*c<2*(m+1)))) := by
  have p := a.1
  unfold room at p
  rw [padFlag,packet_zero a,packet_one a,closed_one a,packet_one a,offer_some,offer_some,offer_some]
  apply Bool.eq_iff_iff.mpr
  simp [filler]
  omega

theorem select_pre (a : room n m c) (p : g<2*c) (v : Stream) (b : Bool) :
    select (turn c b (11*g)) (offer m v 0 g) (offer m v (2*c) g) (offer m v (4*c) (g+1))
      (decide (g%2=1 ∧ ((g<2*c ∧ m<g/2 ∧ g/2+1<c) ∨ (2*c≤g ∧ g-2*c<2*(m+1)))))=
        want c m b v g := by
  unfold room at a
  rw [turn,decide_eq_false (by unfold delay;omega),Bool.and_false,
    offer,offer,offer,want,if_pos p]
  rw [if_neg (by omega : ¬(2*c≤g ∧ g≤2*c+2*m ∧ (g-2*c)%2=0)),
    if_neg (by omega : ¬(4*c≤g+1 ∧ g+1≤4*c+2*m ∧ (g+1-4*c)%2=0))]
  by_cases h : g%2=0
  · rw [if_pos h,initialLeft]
    by_cases e : g/2≤m
    · rw [if_pos e,if_pos (by omega),Nat.sub_zero];rfl
    rw [if_neg e,if_neg (by omega),decide_eq_false (by omega)]
    rfl
  rw [if_neg h,if_neg (by omega),initialRight]
  by_cases e : m<g/2 ∧ g/2+1<c
  · rw [if_pos e,decide_eq_true (by omega)];rfl
  rw [if_neg e,decide_eq_false (by omega)];rfl

theorem select_post (a : room n m c) (p : 2*c≤g) (v : Stream) (b : Bool) :
    select (turn c b (11*g)) (offer m v 0 g) (offer m v (2*c) g) (offer m v (4*c) (g+1))
      (decide (g%2=1 ∧ ((g<2*c ∧ m<g/2 ∧ g/2+1<c) ∨ (2*c≤g ∧ g-2*c<2*(m+1)))))=
        want c m b v g := by
  unfold room at a
  rw [turn,decide_eq_true (by unfold delay;omega),Bool.and_true,
    offer,offer,offer,want,if_neg (by omega : ¬g<2*c),letter]
  rw [if_neg (by omega : ¬(0≤g ∧ g≤0+2*m ∧ (g-0)%2=0))]
  by_cases h : g-2*c<2*(m+1)
  · rw [if_pos h,if_neg (by omega : ¬(4*c≤g+1 ∧ g+1≤4*c+2*m ∧ (g+1-4*c)%2=0))]
    by_cases e : (g-2*c)%2=0
    · rw [if_pos e,if_pos (by omega)];rfl
    rw [if_neg e,if_neg (by omega),decide_eq_true (by omega)];rfl
  rw [if_neg h,if_neg (by omega : ¬(2*c≤g ∧ g≤2*c+2*m ∧ (g-2*c)%2=0)),
    decide_eq_false (by omega)]
  by_cases e : 4*c≤g+1 ∧ g+1≤4*c+2*m ∧ (g+1-4*c)%2=0
  · rw [if_pos e,if_pos (by omega),show g+1-4*c=g-2*c-(2*c-1) by omega];rfl
  rw [if_neg e,if_neg (by omega)];rfl

theorem content (a : ready n m c b v) (g : Nat) :
    decode (lanes n m c b v 0) (lanes n m c b v 1) (lanes n m c b v 2) g
      (turn c b (11*g))=want c m b v g := by
  rw [decode,pad_gate a,packet_zero a,packet_one a,packet_two a]
  by_cases e : g<2*c
  · exact select_pre a.1 e _ _
  exact select_post a.1 (by omega) _ _

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
