import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialAdd

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Unsigned sum and carry from three physical literals. There are no
filler ones in the ten-cell register. The complete ten-cell state
returns after sixteen Q pulses, and the sum and carry jointly drive
the next raw cell between ticks 24 and 25.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Adder.Plain

def start (a b c : Bool) := a.toNat+4*b.toNat+32*c.toNat

def state (a b c : Bool) := Repeat.manyBits (stack 2) (start a b c) % 2^10

theorem certified (a b c : Bool) :
    Repeat.manyBits (stack 16) (start a b c) % 2^10=start a b c ∧
    (state a b c).testBit 8=carryBit a b c ∧
    (state a b c).testBit 9=sum a b c := by
  decide +revert +kernel

theorem input (a b c : Bool) (j : Nat) :
    (start a b c).testBit j=if j=0 then a else if j=2 then b else if j=5 then c else false := by
  by_cases h : j<6
  · have q : ∀x y z : Bool, ∀i : Fin 6,
        (start x y z).testBit i=if i.val=0 then x else if i.val=2 then y else if i.val=5 then z else false :=
      by decide +kernel
    exact q a b c ⟨j,h⟩
  have e : start a b c<2^6 := by decide +revert +kernel
  have g := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h)))
  rw [g,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

variable {a₀ b₀ c₀ : Bool}

def Set (s : Tape) (a b c : Bool) := ∀j<10,s j=(start a b c).testBit j

theorem reset (h : Set s a₀ b₀ c₀) (l : Nat) : Set (applyAt quick (16*l) s) a₀ b₀ c₀ := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Nat.mul_succ,Nat.add_comm,shift]
    intro j hj
    have e := (certified a₀ b₀ c₀).1
    change fillTrace (stack 16) _ j=_
    rw [fillLocalMany ih _ _ hj,Repeat.many_ok]
    have g := congrArg (fun w : Nat=>w.testBit j) e
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and] using g

theorem active (h : Set s a₀ b₀ c₀) (l : Nat) :
    applyAt quick (2+16*l) s 8=carryBit a₀ b₀ c₀ ∧
    applyAt quick (2+16*l) s 9=sum a₀ b₀ c₀ := by
  rw [shift]
  have e (j : Nat) (hj : j<10) : applyAt quick 2 (applyAt quick (16*l) s) j=(state a₀ b₀ c₀).testBit j := by
    change fillTrace (stack 2) _ j=_
    rw [fillLocalMany (reset h l) _ _ hj,Repeat.many_ok,state,Nat.testBit_mod_two_pow,decide_eq_true hj,
      Bool.true_and]
  rw [e 8 (by decide),e 9 (by decide)]
  exact (certified _ _ _).2

def due (l : Nat) := 12*(2+16*l)

theorem compute (h : Set s a₀ b₀ c₀) (l : Nat) :
    let y := Degree.traceAt s (due l)
    y 9=sum a₀ b₀ c₀ ∧ y 8=carryBit a₀ b₀ c₀ ∧
    Degree.traceAt s (due l+1) 10=(y 10 ^^ (a₀ || b₀ || c₀)) := by
  have e (j : Nat) : Degree.traceAt s (due l) j=applyAt quick (2+16*l) s j := Wire.project _ _ _
  obtain ⟨u,v⟩ := active h l
  dsimp only
  rw [Degree.step s (due l) 8,e 9,e 8,u,v]
  have a : ∀p q r : Bool,(sum p q r || carryBit p q r)=(p || q || r) := by decide
  simp [a]

end Adder.Plain

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
