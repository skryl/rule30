import Rule30.CopperDartEdit
import Rule30.CouplerAdjacent

/-! Use the adjacent receiver at gap one and the ordinary NAND receiver
otherwise. Their packet phases agree because the extra delay is thirteen. -/
namespace Rule30.Copper.Dart
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Duo (active negative)
variable {x : Row} {g : Nat} {d : Int} {a b : Bool}
open Packet

theorem sight (h : Ready x d g a b) (i : Nat) (l : ↑i<east g) :
    x (d+1+↑i)=if 1+↑i=east g then a else
      if 1+↑i=west g then !b else (stock g).testBit i := by
  split
  · rw [Int.add_assoc,‹1+↑i=east g›,h.2.1]
  split
  · rw [Int.add_assoc,‹1+↑i=west g›,h.2.2.1]
  by_cases p : 1+↑i<west g
  · rw [h.1 _ (by omega),Queue.Tower.Sentry.Canal.upper]
  rw [h.2.2.2 _ (by omega) (by omega)]
  by_cases f : g=1
  · have v : west g = 33 := by rw [west,if_pos f]
    have e : east g = 34 := by rw [east,if_pos f]
    omega
  rw [stock,if_neg f]
  rw [west,if_neg f] at p
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x04fc14be<2^27)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem adjacent (h : Ready x d 1 a b) : Coupler.Adjacent.Gate x d a b := by
  refine ⟨station h (by decide),?_⟩
  have z : ∀i : Fin 34, ∀a b : Bool,
      (if (1:Int)+↑i.val=34 then a else if (1:Int)+↑i.val=33 then !b
        else (stock 1).testBit i.val)=(Coupler.Adjacent.key a b).testBit i.val := by decide +kernel
  intro i l
  rw [sight h i (by change (i:Int)<34;omega)]
  exact (z ⟨i,l⟩ a b).symm

theorem longer (h : Ready x d g a b) (p : 0<g) (f : g≠1) :
    Coupler.Nand.Gate x d (even g) a b := by
  refine ⟨station h p,?_⟩
  have z : ∀i : Fin 31, ∀a b e : Bool,
      (if (1:Int)+↑i.val=31 then a else if (1:Int)+↑i.val=28+↑e.toNat then !b
        else (stock 2).testBit i.val)=(Coupler.Nand.key e a b).testBit i.val := by decide +kernel
  intro i l
  rw [sight h i (by rw [east,if_neg f];omega),east,west,stock,if_neg f,if_neg f,if_neg f]
  exact (z ⟨i,l⟩ a b (even g)).symm

def latency (g : Nat) := if g=1 then 87 else 74

theorem send (h : Ready x d g a b) (p : 0<g) (e : active a b) :
    trace x d 2 (latency g) ∧ Queue.Tower.Sentry.Canal.Pulse (run x (latency g)) d := by
  by_cases f : g=1
  · subst g;exact (adjacent h).fire e
  rw [latency,if_neg f]
  exact (longer h p f).fire e

theorem locked (h : Ready x d g true true) (p : 0<g) : Off x d := by
  by_cases f : g=1
  · subst g;exact (adjacent h).lock.1
  exact (longer h p f).lock.1

end Rule30.Copper.Dart
