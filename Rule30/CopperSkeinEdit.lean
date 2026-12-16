import Rule30.CopperWeftVertical

/-! A single physical edit on the state indicator at i+4 redirects either live packet into the other state's ordinary next transition. -/
namespace Rule30.Copper.Skein
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → switchBit
set_option Elab.async false

open Center.Reverse (word)

def pin (a : Bool) : State := if a then .first else .second

variable {x : Row} {n : Nat} {a : Bool}

theorem raw (h : Packet x n (pin a)) : x (atSite n+4)=a := by
  rw [h.tag.1]
  cases a <;> decide

theorem middle {b : State} (h : Packet x n b) : x (atSite n+6)=decide (b=.second) := by
  have g : (word x (atSite n) 10).testBit 6=x (atSite n+6) := Center.word_bit _ _ (by decide)
  rw [←g]
  have f := h.read
  cases b <;> rw [Holds] at f
  · rcases f with u|u <;> rw [u] <;> decide
  · rw [f];decide
  rw [f];decide

theorem flipped (x : Row) (i : Int) :
    word (switchBit x (i+4)) i 10=(word x i 10 ^^^ 16) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor,show 16=2^4 from rfl,Nat.testBit_two_pow]
  by_cases l : k<10
  · rw [Center.word_bit _ _ l,Center.word_bit _ _ l,switchBit]
    split
    · rw [decide_eq_true (by omega),Bool.xor_true]
    rw [decide_eq_false (by omega),Bool.xor_false]
  have p := Nat.pow_le_pow_right (show 0<2 from by decide) (show 10≤k by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) p),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) p),
    decide_eq_false (by omega)]
  decide

def route := 0x8f0cc9e3c33278f0ccf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem accept (a : Bool) (z : Nat) (g : Holds (pin a) z) :
    (preimage 10 route (Op.swap.act (pin (!a))) 78).testBit (z ^^^ 16)=true := by
  cases a
  · rw [pin] at g
    change z=609 at g
    rw [g];decide +kernel
  change z=49 ∨ z=817 at g
  rcases g with u|u <;> rw [u] <;> decide +kernel

def change (x : Row) (n : Nat) := switchBit x (atSite n+4)

theorem swap (h : Packet x (n+3) (pin a)) :
    Packet (run (change x (n+3)) 78) n (Op.swap.act (pin (!a))) ∧
    Clear (change x (n+3)) (atSite n) 78 := by
  apply execute (w:=10) (f:=route) (by decide) (by decide)
  rw [show atSite n+drift route 78=atSite (n+3) by
    rw [show drift route 78=39 by decide +kernel];unfold atSite site;omega]
  constructor
  · intro i l
    rw [change,switchBit,if_neg (by omega),h.1 _ l]
    exact same (by rw [show phaseAt route 78=124-39*78+39 by decide +kernel];omega)
  rw [change,flipped]
  exact accept _ _ h.read

end Rule30.Copper.Skein
