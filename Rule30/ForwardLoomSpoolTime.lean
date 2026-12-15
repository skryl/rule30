import Rule30.ForwardLoomSpoolLanguage

/-! Compute the frame offset using two literal raw launch ranks.
It is exactly the duration of the preceding positive-time run.
The aperture remains in the future for every admitted tape. -/
namespace Rule30.ForwardLoom.Spool
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (elapsed state reaches live)
open Rotor.Front.Pair.Compass.Queue (launch limit)
open Spark.Source (program)
open Fold (period budget limitTime)

def address (n : Nat) (w : Word) := 3*steps n w
def delta (n : Nat) (w : Word) := launch (address n w) w-launch 0 (older n w)
def date (n : Nat) (w : Word) := Fold.delay n (older n w)+delta n w
def age (n : Nat) (w : Word) := budget n-date n w
def offset (n : Nat) (w : Word) := period n*delta n w
def start (n : Nat) (w : Word) := period n*date n w
def ticks (n : Nat) (w : Word) := period n*age n w

variable {n : Nat} {w : Word}

namespace Past

theorem authentic (p : Past n w) : delta n w=elapsed program (older n w) (steps n w) := by
  rw [elapsed,p.link];rfl

theorem startAge (p : Past n w) : launch 0 (older n w)+delta n w=launch (address n w) w := by
  have g := (reaches p.prior).2
  rw [p.link,←p.authentic] at g
  exact g

theorem skipped (p : Past n w) : 0<delta n w := by
  have a := Fold.increasing n p.prior p.low
  rw [Fold.stamp,Fold.stamp,←p.authentic] at a
  exact Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) a)

theorem enough (p : Past n w) : date n w<budget n := by
  have u := p.high;have v := p.positive;have := Spark.Source.popSmall n
  have a : Fold.delay n (older n w)≤2^(3*Fold.index n-2) := by
    apply Nat.le_trans (Rotor.Front.Pair.Compass.Queue.range _ _).2
    apply Nat.pow_le_pow_right (by decide)
    rw [limit,Fold.sorted,Fold.sizePairs,p.former,Fold.size,Fold.index]
    omega
  have b : launch (address n w) w≤2^(3*Fold.index n-2) := by
    apply Nat.le_trans (Rotor.Front.Pair.Compass.Queue.range _ _).2
    apply Nat.pow_le_pow_right (by decide)
    rw [limit,address,p.current,size,Fold.index]
    omega
  have f : 3*Fold.index n=(3*Fold.index n-2)+2 := by unfold Fold.index;omega
  have := Nat.two_pow_pos (3*Fold.index n-2)
  have := p.startAge
  rw [date,budget]
  conv => rhs;rw [f,Nat.pow_add,show 2^2=4 by decide]
  omega

theorem finish (p : Past n w) : date n w+age n w=budget n :=
  Nat.add_sub_of_le (Nat.le_of_lt p.enough)

theorem total (p : Past n w) : start n w+ticks n w=limitTime n := by
  rw [start,ticks,←Nat.mul_add,p.finish];rfl

theorem equalTime (p : Past n w) : delta n w+age n w=Fold.age n (older n w) := by
  have := p.finish
  unfold Fold.age date at *;omega

end Past

theorem moved (n : Nat) (w : Word) :
    Fold.elapsed n (older n w)+offset n w=start n w := by
  rw [Fold.elapsed,offset,start,date,Nat.mul_add]

theorem multiple (n : Nat) (w : Word) : 143∣start n w := by
  rw [start,period,Fold.composite]
  exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd
    (Nat.dvd_mul_right_of_dvd (by decide : 143∣Lens.factor 134) _) _) _

end Rule30.ForwardLoom.Spool
