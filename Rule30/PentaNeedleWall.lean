import Rule30.PentaNeedleFilm
import Rule30.PentaNeedleSwitch
import Rule30.PentaNeedleSource

/-! The entire initial experiment has just one free cell. Its
physical coordinates are absolute. A single precomputed row is
shared and the input bit is put at 201565. -/
namespace Rule30.Penta.Needle.One
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

def source (b : Bool) : Row := fun j => (packed b).testBit (j+7810).toNat

theorem one (b : Bool) : source b (-1)=b := by cases b <;> decide +kernel

set_option exponentiation.threshold 8000 in
theorem outside (j : Int) (l : j≠ -1) : source false j=source true j := by
  rw [source,source,single,Nat.testBit_xor,Nat.testBit_two_pow,
    decide_eq_false (by omega),Bool.xor_false]

theorem bottom (b : Bool) : Top (source b) (-7810) (packed b) := by
  intro i
  rw [source,show (-7810+↑i+7810:Int).toNat=i by omega]

theorem ready : Dual.Ready source 2338 3901 (-1571) := by
  refine Dual.certified ?_ certificate
  intro b
  rw [show (-1571:Int)-↑(2338+3901:Nat)= -7810 by decide]
  exact bottom b

theorem origin (b : Bool) : Top (source b) (-8) (data b) := by
  have h := (bottom b).higher 7802
  rw [show (-7810:Int)+↑(7802:Nat)= -8 by decide,
    show packed b >>> 7802=data b by cases b <;> decide +kernel] at h
  exact h

def reference := Inverter.connect (source false) 6239 (-1571)
def row (b : Bool) : Row := fun j => if j=201565 then b else reference j

theorem only (b : Bool) (j : Int) :
    row b j=if j=201565 then b else reference j := rfl

theorem move : Inverter.shift 6239 (-1571)=201566 := by decide +kernel
theorem place : Inverter.place 6239=199995 := by decide +kernel

theorem mounted (b : Bool) : row b=Inverter.connect (source b) 6239 (-1571) := by
  funext j
  rw [row]
  split
  · next l =>
    subst j
    rw [Inverter.right _ _ _ _ (by rw [place];decide),move,
      show (201565:Int)-201566= -1 by decide,one]
  next l =>
    cases b
    · rfl
    by_cases v : j<Inverter.place 6239-↑(6239:Nat)
    · have g : Pin.past (source false) 6239 (-1571)=
          Pin.past (source true) 6239 (-1571) := ready.prior
      exact Inverter.common g v
    rw [reference,Inverter.right _ _ _ _ (by omega),Inverter.right _ _ _ _ (by omega),
      move,outside _ (by omega)]

theorem region (b : Bool) (u : Nat) (j : Int) (l : -7810≤j-↑u) :
    run (row b) u (j+201566)=run (source b) u j := by
  rw [mounted,←move,Inverter.original _ _ _ _ _ (by omega)]

end Rule30.Penta.Needle.One
