import Rule30.TwoSixValveSquareResponse

/-!
An unmodified Rule 30 orbit transfers an earlier raw bit to a
later tap. Start an occurrence divider on the preceding tap.
Take its first positive carry at which the source and destination
agree simultaneously. No source bit is latched by this receiver.
-/
namespace Rule30.Two.Six.Valve.Archive
open Ray.Field (Board Calibrated)
open Track (Line First Found)
open Arithmetic (Tape)

def receive (s : Board) (z : Line) (a i j : Nat) : Tape := fun k =>
  Learn.clock (Pipe.live s (z.sites (i-1))) i a k &&
    (Track.raw s z (a+k) i == Track.raw s z (a+k) j)

def Flight (s : Board) (z : Line) (a i j k : Nat) := First (receive s z a i j) 1 k

def factor (s : Board) (a i j : Nat) :=
  if Pipe.input s a i=Pipe.input s a j then 2 else 1

variable {s : Board} {z : Line} {a n i j k d : Nat}

theorem steady (h : Calibrated s) (l : j<i) (a d : Nat) :
    Pipe.input s (a+2^i*d) j=Pipe.input s a j := by
  rw [Pipe.read h,←Log.after_add,Log.keep (h.after _) l,Pipe.read h]

theorem inverted (h : Calibrated s) (a i : Nat) :
    Pipe.input s (a+2^i) i= !Pipe.input s a i := Track.antiperiod h i a

theorem test (h : Calibrated s) (f : Found s n z) (x : i<n) (l : j<i) :
    receive s z a i j k=true ↔ 2^i ∣ k ∧ Pipe.input s (a+k) i=Pipe.input s (a+k) j := by
  rw [receive,Bool.and_eq_true,beq_iff_eq,Track.raw,Track.raw,
    f.taps h (by omega),f.taps h x,f.taps h (by omega),Learn.clock_exact h]
  rfl

theorem first (h : Calibrated s) (f : Found s n z) (x : i<n) (l : j<i) (a : Nat) :
    Flight s z a i j (2^i*factor s a i j) := by
  have p := Nat.two_pow_pos i
  have step1 : Pipe.input s (a+2^i) j=Pipe.input s a j := by simpa using steady h l a 1
  have step2 : Pipe.input s (a+2^i*2) i=Pipe.input s a i := by
    rw [Nat.mul_two,←Nat.add_assoc,inverted h,inverted h,Bool.not_not]
  refine ⟨by unfold factor;split <;> omega,?_,?_⟩
  · rw [test h f x l,steady h l]
    refine ⟨Nat.dvd_mul_right ..,?_⟩
    rw [factor]
    split
    · rw [step2];assumption
    rw [Nat.mul_one,inverted h]
    exact (Bool.eq_not_of_ne (Ne.symm (by assumption))).symm
  intro k p0 lt
  apply Bool.eq_false_iff.mpr
  rw [Ne,test h f x l]
  rintro ⟨⟨b,rfl⟩,e⟩
  have y := Nat.lt_of_mul_lt_mul_left lt
  unfold factor at y
  have u : 0<b := Nat.pos_of_mul_pos_left p0
  split at y
  · have : b=1 := by omega
    rw [this,Nat.mul_one,inverted h,step1] at e
    exact (show ∀ x y : Bool, x=y → (!x)=y → False by decide) _ _ (by assumption) e
  omega

theorem Flight.exact (h : Calibrated s) (f : Found s n z) (x : i<n) (l : j<i)
    (e : Flight s z a i j k) : k=2^i*factor s a i j :=
  First.unique e (first h f x l a)

theorem Flight.transfer (h : Calibrated s) (f : Found s n z) (x : i<n) (l : j<i)
    (e : Flight s z a i j k) :
    (s.after (a+k)).read i=(s.after a).read j ∧
    ∀ b, b<i → (s.after (a+k)).read b=(s.after a).read b := by
  obtain ⟨⟨b,rfl⟩,y⟩ := (test h f x l).mp e.2.1
  constructor
  · rw [←Pipe.read h,y,steady h l,Pipe.read h]
  intro a t
  rw [←Pipe.read h,steady h t,Pipe.read h]

end Rule30.Two.Six.Valve.Archive
