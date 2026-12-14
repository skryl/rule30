import Rule30.CompassFourWall

/-!
The left background serves as a reference for the high bits.
XOR with this fixed tape reduces to the standard odometer.
All address and timing laws below refer to two ordinary
unmodified Rule 30 runs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Counter.Wall
open Ruler
open Arithmetic (Tape Transform Unitriangular iterate)
open Odometer (Clock blank)
open Memory (memory attach)

def twist : Transform := fun v i => v i ^^ memory base i
def delay (r : Nat) : Transform := fun v => Memory.pass key start r (twist v)
def cycle : Transform := fun v => twist (delay 16 v)

theorem twist.lawful : Unitriangular twist := by
  intro u v i _
  exact (show ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c))=(a ^^ b) by decide)
    (u i) (v i) (memory base i)

theorem delay.lawful (r : Nat) : Unitriangular (delay r) :=
  twist.lawful.comp (Memory.pass.lawful key start r)

theorem cycle.lawful : Unitriangular cycle := by
  unfold cycle
  exact Unitriangular.comp (f:=delay 16) (g:=twist) (delay.lawful 16) twist.lawful

theorem snap.assembled (n : Nat) :
    attach key start (memory (snap (16*n)))=snap (16*n) := by
  funext j
  rw [attach]
  split
  · rw [memory,show (-1:Int)-↑(-1-j).toNat=j by omega]
  · have h := snap.ready n j.toNat
    rw [Int.toNat_of_nonneg (by omega)] at h
    exact h.symm

theorem snap.after (n r : Nat) :
    memory (snap (16*n+r))=delay r (twist (memory (snap (16*n)))) := by
  have inv (v : Tape) : twist (twist v)=v := by funext i;simp [twist]
  rw [delay,inv,Memory.pass,snap.assembled,snap,Nat.mul_add,add]
  rfl

theorem returns (n : Nat) :
    iterate cycle n blank=twist (memory (snap (16*n))) := by
  induction n with
  | zero =>
    funext i
    simp [snap,origin,iterate,twist,blank]
  | succ n ih =>
    change cycle (iterate cycle n blank)=_
    rw [ih,Nat.mul_succ,snap.after,cycle]

def clock : Clock where
  step := cycle
  lawful := cycle.lawful
  bound := limit
  live i := by
    rw [returns,twist,memory,memory]
    exact (show ∀ a b : Bool, a≠b → (a ^^ b)=true by decide) _ _ (changed i)

def ray (i : Nat) := (-1:Int)-↑(clock.tap i)

theorem fresh (i : Nat) :
    -1-↑(limit i)≤ray i ∧ ray i≤ -1-(i:Int) ∧ ray (i+1)<ray i := by
  have low : i≤clock.tap i := by
    induction i with
    | zero => omega
    | succ i ih => have := clock.grows i;omega
  have high : clock.tap i≤limit i := clock.bounded i
  have step := clock.grows i
  unfold ray
  omega

theorem raw_at (n r : Nat) :
    memory (snap (16*n+r))=delay r (clock.state n) := by
  rw [snap.after,← returns]
  simp only [Clock.state,clock]

/-- On each return and in each intervening phase, an offset of
2^i groups creates its rightmost difference at precisely ray i. -/
theorem carry (n r i : Nat) :
    Rightmost (snap (16*(n+2^i)+r)) (snap (16*n+r)) (ray i) := by
  constructor
  · have e := clock.flip (delay.lawful r) n i
    rw [Clock.sample,Clock.sample,← raw_at,← raw_at,memory,memory] at e
    rw [ray,e]
    simp
  intro j hj
  by_cases h : 0≤j
  · have good (u : Nat) : Ready (snap (16*u+r)) key (orbit key start r) := by
      rw [snap,Nat.mul_add,add]
      exact (snap.ready u).forever r
    have e := (good (n+2^i) j.toNat).trans (good n j.toNat).symm
    rwa [Int.toNat_of_nonneg h] at e
  have d : (-1-j).toNat<clock.tap i := by unfold ray at hj;omega
  have e := clock.same (delay.lawful r) n i _ d
  rwa [← raw_at,← raw_at,memory,memory,show -1-(↑(-1-j).toNat:Int)=j by omega] at e

theorem even (n r i m : Nat) :
    ∀ j≥ray i, snap (16*(n+2^(i+1)*m)+r) j=snap (16*n+r) j := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro j hj
    rw [Nat.mul_succ,← Nat.add_assoc]
    have u := (fresh i).2.2
    exact ((carry _ r (i+1)).2 j (by omega)).trans (ih j hj)

theorem odd (n r i m : Nat) :
    Rightmost (snap (16*(n+2^i*(2*m+1))+r)) (snap (16*n+r)) (ray i) := by
  rw [Nat.mul_add (2^i) (2*m) 1,Nat.mul_one,← Nat.mul_assoc (2^i),← Nat.pow_succ,
    Nat.add_comm (2^(i+1)*m),← Nat.add_assoc]
  have e := even (n+2^i) r i m
  have h := carry n r i
  constructor
  · rw [e _ (by omega)]
    exact h.1
  intro j hj
  exact (e _ (by omega)).trans (h.2 _ hj)

def high (z : Row) (r w : Nat) := clock.decode (delay r) (memory z) w

theorem decode (n r w : Nat) : high (snap (16*n+r)) r w=n%2^w := by
  apply clock.read (delay.lawful r)
  intro i _
  rw [raw_at,Clock.sample]

theorem locality {z z' : Row} (r w : Nat)
    (same : ∀ i<w, z (ray i)=z' (ray i)) : high z r w=high z' r w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have low := ih (fun i hi => same i (by omega))
    have atW := same w (by omega)
    unfold high at *
    unfold ray at atW
    rw [Clock.decode,Clock.decode,low]
    simp only [memory,atW]

end Rule30.Rotor.Front.Pair.Compass.Four.Counter.Wall
