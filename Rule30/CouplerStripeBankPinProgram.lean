import Rule30.CouplerStripeBankPinLink
import Rule30.CouplerStripeBankPinSix

/-! A program has just two literal cells per instruction, a fixed high and blanks. Only the remaining length enters the spacing. The encoder never evaluates any instruction. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Pin

def phase (w : Nat) := if w=2 then 1 else if w=6 then 15 else visit w 1-1

def size : Nat → Nat
  | 0 => 2
  | n+1 => size n + 2*(phase (size n)+1)

def span (xs : List Bits) := size xs.length
def start (xs : List Bits) := phase (span xs)
def base (p : Bits) : Row := fun i => if i=9 then p.1 else if i=8 then p.2 else false
def put (p : Bits) (t : Nat) (r : Row) : Row := fun i =>
  if 8≤i then base p i else
  if 10+shift t<i then false else if i=10+shift t then true else r (i-shift t)

def tape : Bits → List Bits → Row
  | p, [] => base p
  | p, q::xs => put p (start xs) (tape q xs)

def Loaded (x : Row) (p : Bits) (xs : List Bits) :=
  ∀i,range (span xs) i → x i=tape p xs i

def step (p : Bits) (c : Bool) : Bits := (p.1,p.2 ^^ (c && p.1))

theorem supported (x : Row) (w : Nat) : Aligned x (phase w) w := by
  rw [phase]
  by_cases h : w=2
  · subst w
    exact pair x 0
  rw [if_neg h]
  split
  · next e => subst w;exact six _
  exact wide x w 0

theorem positivePhase (w : Nat) : 0<phase w := by
  unfold phase visit period
  have u := Nat.two_pow_pos w
  split <;> first | omega | split <;> omega

theorem width (q : Bits) (xs : List Bits) :
    span (q::xs)=span xs + 2*(start xs+1) := by rw [span,List.length_cons,size];rfl

theorem enough (xs : List Bits) : 2≤span xs := by
  cases xs with
  | nil => exact Nat.le_refl 2
  | cons q xs => rw [width];omega

theorem before (p : Bits) (xs : List Bits) (i : Int) (l : i<10-↑(span xs)) :
    tape p xs i=false := by
  induction xs generalizing p i with
  | nil =>
    rw [tape,base]
    change i<10-↑(2:Nat) at l
    rw [if_neg (by omega),if_neg (by omega)]
  | cons q xs ih =>
    rw [width] at l
    have a := enough xs
    rw [tape,put,if_neg (by omega),if_neg (by unfold shift;omega),
      if_neg (by unfold shift;omega)]
    exact ih _ _ (by unfold shift;omega)

theorem cells (p : Bits) (xs : List Bits) :
    tape p xs 9=p.1 ∧ tape p xs 8=p.2 := by
  cases xs <;> exact ⟨rfl,rfl⟩

theorem small : size 1=6 ∧ size 2=38 := by decide +kernel

end Pin

end Rule30.WriteChain.Bank
