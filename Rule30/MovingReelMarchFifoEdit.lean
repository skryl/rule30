import Rule30.MovingReelMarchFifoSeed

/-!
A diagnostic on the generated ports. AND on 11 and OR on 00 are
fixed states. Flipping either emitted cell in isolation gives
the new queue specified by the gate on that changed operand.
-/
namespace Rule30.MovingReel.March.Fifo
open Drive (Program skip)
open Cache (At keep)
open Center.Reverse (word)
open ForwardLoom.Braid (view)

def latch (v : Bool) : Gate := fun a b=> if v then a && b else a || b
def edit (z : Row) (t : Nat) : Row := fun j=>
  if j=position t+12 then !run z (26*t) j else run z (26*t) j
def altered (z : Row) (t : Nat) := view (edit z t) (position t)

variable {p : Program} {z : Row} {v : Bool} {x i : Nat}

theorem flipped (a : At p z i 24 x) : At (skip p i) (altered z i) 0 24 (x ^^^ 2^12) := by
  have e (y : Row) : station y 0=y := by
    rw [station,Nat.mul_zero,run,show position 0=0 by decide]
    funext j;simp [view]
  constructor
  · rw [e,show skip (skip p i) 0=skip p i by funext j;simp [skip]]
    intro j l
    rw [altered,view,edit,if_neg (by omega)]
    exact a.west j l
  rw [e]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases l : j<24
  · rw [Center.word_bit _ _ l,Nat.testBit_xor,Nat.testBit_two_pow,
      ←a.data,Center.word_bit _ _ l,station,view,altered,view,edit]
    by_cases f : 12=j
    · subst j;simp
    simp [f,show position i+↑j≠position i+12 by omega]
  have u : x ^^^ 2^12<2^24 :=
    Nat.xor_lt_two_pow (by rw [←a.data];exact Center.Reverse.short ..) (by decide)
  rw [←Nat.mod_eq_of_lt (Center.Reverse.short ..),←Nat.mod_eq_of_lt u,
    Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_false l,Bool.false_and,Bool.false_and]

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

theorem changeHead (h : At p z i 24 (pair v v)) (e : Frame p i (latch v)) :
    At (skip p (i+1)) (altered z (i+1)) 4 24 (pair v (!v)) := by
  have a := flipped (applyStep h e.head (firstOK ..))
  have c0 : skip p (i+1) 0=some (emit (latch v)) := e.tail
  have c1 : skip p (i+1) 1=some keep := e.k1
  have c2 : skip p (i+1) 2=some keep := e.k2
  have c3 : skip p (i+1) 3=some keep := e.k3
  cases v
  · have r := applyStep a c0 (v:=0x9568f7) (mask:=0x1f8607a) (by decide +kernel)
    have s := applyStep r c1 (v:=0xef98f7) (mask:=0x12ea89c) (by decide +kernel)
    have t := applyStep s c2 (v:=0x4f98f7) (mask:=0x2d6cd0a) (by decide +kernel)
    exact applyStep t c3 (mask:=0x16d07c5) (by decide +kernel)
  have r := applyStep a c0 (v:=0xcc3fcd) (mask:=0x7ab23c) (by decide +kernel)
  have s := applyStep r c1 (v:=0xf7d8f7) (mask:=0x2c4c736) (by decide +kernel)
  have t := applyStep s c2 (v:=0x1598f7) (mask:=0x151ff08) (by decide +kernel)
  exact applyStep t c3 (mask:=0x23f006f) (by decide +kernel)

theorem changeTail (h : At p z i 24 (pair v v)) (e : Frame p i (latch v)) :
    At (skip p (i+2)) (altered z (i+2)) 3 24 (pair (!v) (!v)) := by
  have r := applyStep h e.head (firstOK ..)
  have a := flipped (applyStep r e.tail (certified (latch v) v v).1)
  have c1 : skip p (i+2) 0=some keep := e.k1
  have c2 : skip p (i+2) 1=some keep := e.k2
  have c3 : skip p (i+2) 2=some keep := e.k3
  cases v
  · have s := applyStep a c1 (v:=0xbd98f7) (mask:=0x223f9b0) (by decide +kernel)
    have t := applyStep s c2 (v:=0xf7d8f7) (mask:=0x755418) (by decide +kernel)
    exact applyStep t c3 (mask:=0x151ff08) (by decide +kernel)
  have s := applyStep a c1 (v:=0x7578f7) (mask:=0x3209c3f) (by decide +kernel)
  have t := applyStep s c2 (v:=0xef98f7) (mask:=0xbab08b) (by decide +kernel)
  exact applyStep t c3 (mask:=0x2d6cd0a) (by decide +kernel)

end Rule30.MovingReel.March.Fifo
