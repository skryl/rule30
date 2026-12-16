import Rule30.CompassQueueBinaryEdge
import Rule30.CouplerBit

/-! Each successive source symbol forces one literal tap of
every row passing the corresponding finite-band parse. The
polarity depends only on the clock and the earlier symbols. -/
namespace Rule30.QueueVeto.Wire
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock)
open Pulse (Word)

variable {c : Clock} {x y : Row} {a d j r : Nat}

def bias (c : Clock) (r a : Nat) := c.row (c.offset a (r+1)) (c.tap r)

theorem reduce (h : c.check x a j=true) (l : r≤j) : c.check x a r=true := by
  have u : c.check (c.row (c.offset a j)) a r=true := by
    rw [c.test,c.offset_age]
    obtain ⟨k,e⟩ := Nat.pow_dvd_pow 2 l
    rw [e,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  rw [Clock.check,c.band] at h u ⊢
  intro i m n
  have q : c.tap j≤c.tap r := by
    rcases Nat.eq_or_lt_of_le l with rfl|v
    · exact Int.le_refl _
    exact Int.le_of_lt (c.decreasing v)
  exact (h i (by omega) n).trans (u i m n)

theorem pin (h : c.check x (a+2^r*d) j=true) (l : r<j) :
    x (c.tap r)=(bias c r a ^^ decide (d%2=1)) := by
  have u : c.check (c.row (c.offset a (r+1)+2^r*d)) (a+2^r*d) (r+1)=true := by
    rw [c.test,←Nat.add_assoc,c.offset_age,Nat.add_right_comm,Nat.add_mul_mod_self_left]
  have g := reduce h l
  rw [Clock.check,c.band] at g u
  have t : c.tap r≤c.d := by unfold Clock.tap;omega
  rw [g _ (c.decrease _) t,←u _ (c.decrease _) t,c.stride,bias]

theorem above (h : c.check x a j=true) (g : c.check y d j=true)
    (l : r≤j) (e : a%2^r=d%2^r) :
    ∀ i>c.tap r, i≤c.d → x i=y i := by
  have t := reduce h l
  have q := reduce g l
  have u : c.check (c.row (c.offset a r)) d r=true := by
    rw [c.test,c.offset_age,Nat.add_mul_mod_self_left,e]
  rw [Clock.check,c.band] at t q u
  intro i m n
  exact (t _ m n).trans ((u _ m n).trans (q _ m n).symm)

variable {k m : Nat} {p w : Word} {b : Bool}

def binaryBias (c : Clock) (k : Nat) (p : Word) :=
  bias c (k+p.length+1) (Queue.Binary.age k (p++[false]))

theorem binary (h : Queue.Binary.parse c m x k (p++(b::w))=true) :
    x (c.tap (k+p.length+1))=(binaryBias c k p ^^ b) := by
  open Queue.Binary in
    have z : age k (p++(b::w)) =
        age k (p++[false])+2^(k+p.length+1)*(b.toNat+2*body w) := by
      rw [age,age,appended,appended,body,show body [false]=1 from rfl,
        Nat.pow_succ,Nat.pow_add,Nat.mul_assoc (2^k) (2^p.length),
        Nat.mul_assoc (2^k) _ (b.toNat+2*body w),←Nat.mul_add]
      congr 1
      simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc,
        Nat.mul_left_comm (2^p.length) 2]
      omega
    rw [parse,z] at h
    have a := pin h (by simp only [bits,List.length_append,List.length_cons];omega)
    rw [show decide ((b.toNat+2*body w)%2=1)=b by
      cases b <;> simp [Bool.toNat] <;> omega] at a
    exact a

def queueBias (c : Clock) (k : Nat) (p : Word) :=
  bias c (k+3*p.length+1) (Queue.launch k p)

theorem queue (h : c.parse x k (p++(b::w))=true) :
    x (c.tap (k+3*p.length+1))=(queueBias c k p ^^ b) := by
  open Queue in
    have z : launch k (p++(b::w)) =
        launch k p+2^(k+3*p.length+1)*(2+b.toNat+4*body w) := by
      rw [launch,launch,extend,body,limit,Nat.pow_succ,Nat.mul_assoc,
        show 4+2*b.toNat+8*body w=2*(2+b.toNat+4*body w) by omega]
      omega
    rw [Clock.parse,z] at h
    have a := pin h (by simp only [Fast.precision,List.length_append,List.length_cons];omega)
    rw [show decide ((2+b.toNat+4*body w)%2=1)=b by
      cases b <;> simp [Bool.toNat] <;> omega] at a
    exact a

end Rule30.QueueVeto.Wire
