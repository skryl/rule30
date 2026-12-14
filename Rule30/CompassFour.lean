import Rule30.CompassFourCheck
import Rule30.RotatingDriver

/-!
A recurrent four-bit register. Sites 5, 4, 1 and 0, in that order,
are literal data cells. Sites 3 and 2 are fixed spacers. Every
program fits in sites 6 through 53. The program and spacers return
in full after every 512 ticks, independent of all four inputs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four
open Ruler
open Plan.Packed (ones update update_bit)

def Holds (x : Row) (n j w : Nat) :=
  ∀ i : Nat, x i=w.testBit (n*i+j)

variable {x : Row} {n j w : Nat}

theorem Holds.step (h : Holds x n j w) : Holds (frame x 1) n j (update n w) := by
  intro i
  rw [tick,show ↑i+1=(↑(i+1:Nat):Int) by omega,show ↑i+2=(↑(i+2:Nat):Int) by omega,
    h,h,h]
  exact (update_bit (L:=n) (i:=i) (j:=j) w).symm

theorem Holds.after (h : Holds x n j w) (t : Nat) :
    Holds (frame x t) n j (sweep n w t) := by
  induction t generalizing x w with
  | zero => rw [origin,sweep];exact h
  | succ t ih => rw [sweep,Nat.add_comm,add];exact ih h.step

abbrev Key := Fin 32768

structure State where
  d : Bool
  b : Bool
  a : Bool
  c : Bool
  deriving DecidableEq, Repr

def act (k : Key) (s : State) : State where
  d := s.d ^^ k.val.testBit 14
  b := s.b ^^ k.val.testBit (slot s.d)
  a := s.a ^^ k.val.testBit (slot s.d+1+s.b.toNat)
  c := s.c ^^ k.val.testBit (slot s.d+3+s.b.toNat+2*s.a.toNat)

def tail (k : Key) (i : Nat) := dictionary.testBit (lanes*i+k.val)

def layout (k : Key) (s : State) : Nat → Bool
  | 0 => s.c
  | 1 => s.a
  | 2 => true
  | 3 => false
  | 4 => s.b
  | 5 => s.d
  | i+6 => tail k i

def Ready (x : Row) (k : Key) (s : State) :=
  ∀ i : Nat, x i=layout k s i

def seed (k : Key) (s : State) : Row := fun j =>
  if j<0 then false else layout k s j.toNat

def read (x : Row) : State := ⟨x 5,x 4,x 1,x 0⟩

def orbit (k : Key) (s : State) : Nat → State
  | 0 => s
  | n+1 => act k (orbit k s n)

variable {x : Row} {k : Key} {s : State}

set_option exponentiation.threshold 1600000 in
theorem layout.blank (k : Key) (s : State) (i : Nat) (hi : 54≤i) :
    layout k s i=false := by
  rw [show i=i-6+6 by omega,layout,tail]
  apply Nat.testBit_lt_two_pow
  have e := dictionary.small
  rw [Nat.one_shiftLeft] at e
  exact Nat.lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide) (by unfold lanes;omega))

theorem seed.ready (k : Key) (s : State) : Ready (seed k s) k s := by
  intro i
  simp [seed]

theorem seed.blank (k : Key) (s : State) (j : Int) (out : j<0 ∨ 54≤j) :
    seed k s j=false := by
  rw [seed]
  split
  · rfl
  exact layout.blank _ _ _ (by omega)

theorem Ready.bits (h : Ready x k s) : read x=s := by
  have e : read x=⟨x (↑(5:Nat)),x (↑(4:Nat)),x (↑(1:Nat)),x (↑(0:Nat))⟩ := rfl
  rw [e,h 5,h 4,h 1,h 0]
  rfl

private theorem plane (d b a c : Nat) (k : Key) (i : Nat) :
    (field d b a c).testBit (lanes*i+k.val)=
      layout k ⟨d.testBit k.val,b.testBit k.val,a.testBit k.val,c.testBit k.val⟩ i := by
  have lt : k.val<lanes := k.isLt
  unfold field
  cases i with
  | zero => rw [Nat.mul_zero,Nat.zero_add,joinBit.here lt];rfl
  | succ i =>
    rw [joinBit.later]
    cases i with
    | zero => rw [Nat.mul_zero,Nat.zero_add,joinBit.here lt];rfl
    | succ i =>
      rw [joinBit.later]
      cases i with
      | zero =>
        rw [Nat.mul_zero,Nat.zero_add,joinBit.here lt,Plan.Packed.ones_bit,decide_eq_true lt]
        rfl
      | succ i =>
        rw [joinBit.later]
        cases i with
        | zero => rw [Nat.mul_zero,Nat.zero_add,joinBit.here lt,Nat.zero_testBit];rfl
        | succ i =>
          rw [joinBit.later]
          cases i with
          | zero => rw [Nat.mul_zero,Nat.zero_add,joinBit.here lt];rfl
          | succ i =>
            rw [joinBit.later]
            cases i with
            | zero => rw [Nat.mul_zero,Nat.zero_add,joinBit.here lt];rfl
            | succ i => rw [joinBit.later];rfl

private theorem pick (k : Key) (v : Bool) : (repeatBit v).testBit k.val=v := by
  have h : k.val<lanes := k.isLt
  cases v <;> simp [repeatBit,h]

private theorem enter (h : Ready x k s) :
    Holds x lanes k.val (first s.d s.b s.a s.c) := by
  intro i
  rw [h,first,plane,pick,pick,pick,pick]

private theorem leave (h : Holds x lanes k.val (last s.d s.b s.a s.c)) :
    Ready x k (act k s) := by
  intro i
  have a (u : Nat) := stripe.correct u 15 k.val k.isLt
  rw [h,last,plane]
  simp only [Nat.testBit_xor,pick,a,act]

/-- All four data bits are updated in place on the same moving
rays. The rest of the right half-line is restored literally. -/
theorem Ready.next (h : Ready x k s) : Ready (frame x 512) k (act k s) := by
  have w := (enter h).after 512
  rw [verified] at w
  exact leave w

theorem Ready.forever (h : Ready x k s) (n : Nat) :
    Ready (frame x (512*n)) k (orbit k s n) := by
  induction n with
  | zero => rw [Nat.mul_zero,origin,orbit];exact h
  | succ n ih => rw [Nat.mul_succ,add,orbit];exact ih.next

theorem physical (k : Key) (s : State) (n : Nat) :
    let t := 512*n
    let y := run (seed k s) t
    (⟨y (5+t),y (4+t),y (1+t),y t⟩ : State)=orbit k s n := by
  have e := ((seed.ready k s).forever n).bits
  simpa only [read,frame,Int.zero_add] using e

end Rule30.Rotor.Front.Pair.Compass.Four
