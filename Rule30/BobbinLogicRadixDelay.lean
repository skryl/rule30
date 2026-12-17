import Rule30.BobbinLogicRadixAffine
import Rule30.BobbinLogicEnergyFrame

/-! Any register admits an exact delay which preserves the whole
multiplicity family. An endpoint law at one date therefore also
holds at all earlier dates. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Radix
open Action (act below rep)
open Branch (rank)
open Energy (still)
set_option Elab.async false

def hold (p : Digit) (k : Nat) (w : Tape) := Recover.code (still p k) (still p k) w

theorem hold.exact (p : Digit) (k : Nat) (w : Tape) :
    Drift.Sends (still p k) (hold p k w) (still p k) w := Recover.realizes _ _ _ rfl

def delay (x : Register) (k : Nat) : Register :=
  ⟨x.write,hold x.write k x.left,hold x.write k x.block,hold x.write k x.right⟩

theorem delay.exact (x : Register) (k n : Nat) :
    turns (input (delay x k) n) k=input x n := by
  let s := still x.write k
  have e : Drift.Sends s (rep (hold x.write k x.block) n) s (rep x.block n) :=
    Scale.copies (hold.exact ..) n
  have v := ((hold.exact x.write k x.left).join e).join (hold.exact x.write k x.right)
  have p : Drift.Sends s (input (delay x k) n).ones s (input x n).ones := v
  have a := Scale.closes (p:=x.write) (a:=(input (delay x k) n).ones) (i:=s) (q:=x.write)
    (by rw [p.1];exact still.closes ..)
  rw [show s.length=k from List.length_replicate,p.2] at a
  exact a

def Uniform (t d : Nat) := ∀x : Register,∀n : Nat,
  (turns (input x (n+d)) t).write=(turns (input x n) t).write

variable {t d u : Nat}

theorem Uniform.earlier (h : Uniform t d) (l : u≤t) : Uniform u d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  intro x n
  have a := h (delay x k) n
  rwa [Nat.add_comm u k,turns.add,turns.add,delay.exact,delay.exact] at a

theorem uniform (t : Nat) : Uniform t (5^rank t) := by
  intro x n
  obtain ⟨y,h⟩ := affine x t n
  have a := h 1
  have b := h 0
  rw [Nat.mul_one] at a
  rw [Nat.mul_zero,Nat.add_zero] at b
  rw [a,b];rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Radix
