import Rule30.QueueDialCollisionResult

/-! Two schedules for the Collision job. The first keeps the
initial command at zero, the second also aligns the earlier loss.
Both use one later appointment across the two inputs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Unison
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
open Collision (machine input now late price strobe tail q Wire sample)
set_option maxRecDepth 4096

structure Rate where
  scale : Nat
  offset : Nat
  odd : scale%2=1

variable (n : Nat) (b : Bool)

def fee := strobe b (late n)
def spacing := (fee n b-strobe b 5)/32

theorem high : strobe b 5<fee n b :=
  Binary.earlier (Collision.table n b 0) rfl (Collision.infinite b _)
    (by have := Collision.large n;omega)

theorem divide : fee n b-strobe b 5=32*spacing n b ∧ spacing n b%2=1 := by
  have a : age 0 (input b)+strobe b 5=price b := Collision.ageAt b 5
  have y : age 0 (input b)+fee n b=age (late n) (now b (late n)).tape :=
    Collision.ageAt b (late n)
  have g : price b%64=32 := by cases b <;> decide +kernel
  conv at y => rhs;rw [age,show late n=6+(late n-6) by have := Collision.large n;omega,Nat.pow_add,Nat.mul_assoc]
  have := high n b
  unfold spacing
  omega

theorem odd : fee n b%2=1 := by
  have h := divide n b
  have f : strobe b 5%2=1 := by cases b <;> decide +kernel
  have := high n b
  omega

def straight : Rate := ⟨fee n (!b),0,odd ..⟩
def both : Rate := ⟨spacing n (!b),512*spacing n b*strobe (!b) 5,(divide ..).2⟩

def laterAt := 512*fee n false*fee n true
def earlyAt := 512*spacing n true*strobe false 5+512*spacing n false*strobe true 5
def together := earlyAt n+512*spacing n true*(32*spacing n false)

namespace Rate
variable (r : Rate)
def stride := 512*r.scale
def date (j : Nat) := r.offset+r.stride*strobe b j
def loss := r.date b 5
def launch := r.date b (late n)
def gap := r.stride*(fee n b-strobe b 5)

theorem positive : 0<r.scale := by have := r.odd;omega
theorem order : r.loss b+r.gap n b=r.launch n b := by
  rw [loss,date,gap,launch,date,Nat.add_assoc,←Nat.mul_add,Nat.add_sub_of_le
    (Nat.le_of_lt (high n b))];rfl

theorem longer : Collision.width n b+2<r.gap n b := by
  have h := Collision.distant n b
  rw [Collision.gap,Collision.tickSize] at h
  apply Nat.lt_of_lt_of_le h
  apply Nat.mul_le_mul_right
  rw [stride]
  have := r.positive
  omega

end Rate

theorem togetherLate :
    (straight n b).date b 0=0 ∧ (straight n b).launch n b=laterAt n := by
  have h : strobe b 0=0 := by cases b <;> rfl
  rw [Rate.launch,Rate.date,Rate.date,h,Nat.mul_zero,Nat.add_zero]
  change 0=0 ∧ 0+512*fee n (!b)*fee n b=_
  cases b <;> simp [laterAt,Nat.mul_right_comm]

theorem togetherBoth :
    (both n b).loss b=earlyAt n ∧ (both n b).launch n b=together n := by
  have e : (both n b).loss b=earlyAt n := by
    cases b <;> simp [Rate.loss,Rate.date,Rate.stride,both,earlyAt,Nat.add_comm]
  rw [←Rate.order,e,Rate.gap,(divide n b).1]
  change earlyAt n=earlyAt n ∧ earlyAt n+512*spacing n (!b)*(32*spacing n b)=_
  cases b <;> simp [together,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Unison
