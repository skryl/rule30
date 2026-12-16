import Rule30.TrackTripletWait

namespace Rule30.TrackTriplet
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line cursor)
open ForwardLoom.Spur
open TrackClock
open Latch (table)
set_option Elab.async false

variable {P w u v : Word} {i j k d m n : Nat} {b : Bool} {H : Prop}

open TrackChime (next value adjacent adjust)

/-- Only the times of high contacts are visible, shifted by a constant.
The moving Walker still selects the contacts. -/
def arrival (P w : Word) (d i : Nat) := d+strobes (table P) (init w) i
def pulses (P w : Word) (d t : Nat) :=
  ∃i,samples P w i=true ∧ arrival P w d i=t

theorem growing (P w : Word) (d : Nat) (a : i<j) :
    arrival P w d i<arrival P w d j := by
  rw [arrival,arrival,physical,physical]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (increasing P w a)
    ((panel (table P)).e.positive _)) _

theorem reflects (a : arrival P w d i<arrival P w d j) : i<j := by
  rcases Nat.lt_trichotomy i j with t|rfl|t
  · exact t
  · omega
  have := growing P w d t
  omega

theorem images (P w : Word) (d i j : Nat) :
    adjacent (pulses P w d) (arrival P w d i) (arrival P w d j) ↔ next (samples P w) i j := by
  have unique (m : Nat) (b : pulses P w d (arrival P w d m)) : samples P w m=true := by
    obtain ⟨n,h,v⟩ := b
    rcases Nat.lt_trichotomy m n with t|rfl|t
    · have := growing P w d t;omega
    · exact h
    have := growing P w d t;omega
  constructor
  · rintro ⟨h,q,g,r⟩
    refine ⟨unique _ h,reflects q,unique _ g,?_⟩
    intro k a b
    cases e : samples P w k with
    | false => rfl
    | true => exact False.elim (r _ (growing P w d a) (growing P w d b) ⟨k,e,rfl⟩)
  rintro ⟨h,q,g,r⟩
  refine ⟨⟨i,h,rfl⟩,growing P w d q,⟨j,g,rfl⟩,?_⟩
  rintro t a b ⟨k,e,rfl⟩
  have := r k (reflects a) (reflects b)
  rw [this] at e
  contradiction

theorem distance (P : Word) (w : Word) (d i j : Nat) :
    (arrival P w d j-arrival P w d i)%35=
      11*(moment P w j-moment P w i)%35 := by
  rw [arrival,arrival,Nat.add_sub_add_left,physical,physical,←Nat.mul_sub,
      scaled]


/-- A Walker high reads the pending CTS head on the same orbit. -/
theorem valid (h : Latch.Emitter P w H) : samples P w=stream P w :=
  funext fun t => Walker.true_bit (table P) (init w) t (h.ongoing t)

theorem high (P w : Word) (i : Nat) :
    stream P w i=true ↔ High (Latch.initial P w) i := by
  change (rest P w i).headD false=true ↔ (rest P w i).head?=some true
  cases rest P w i <;> simp

theorem heard (h : Latch.Emitter P w H) (d i j : Nat) :
    adjacent (pulses P w d) (arrival P w d i) (arrival P w d j) ↔ next (stream P w) i j := by
  rw [images,valid h]

theorem timing (h : Latch.Emitter P w H) (d : Nat) (a : next (stream P w) i j) :
    (arrival P w d j - arrival P w d i)%35=11*value (extra P) (i%8) (j-i)%35 := by
  rw [distance,←gapValue (by rw [valid h];exact a : next (samples P w) i j)]
  omega

end Rule30.TrackTriplet
