import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairBeat

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
At the fifth tick of the receiver, the first raw cell is the active flag. The next three ticks implement the controlled transfer. This exposes a point at which the causal role of the flag can be tested independently.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Port
open Rule30.Grid.Revisit.Visit.Quad.Pulse

variable {x s : Tape} {n i j : Nat} {a b d c z : Bool}

def input (a : Bool) := ((register a).take 5).reverse
def rest (a : Bool) := (register a).drop 5
def final (a : Bool) := ((rest a).take 3).reverse

def step5 (a b d c : Bool) := Repeat.manyBits (input a) (placed b d c)%16
def middle (b d c z : Bool) := step5 false b d c+z.toNat
def out (a b d c z : Bool) := Repeat.manyBits (final a) (middle b d c z)%16

structure Wire (x : Tape) (n : Nat) (a b d c z : Bool) : Prop where
  future : Future x n (rest a)
  bits : Window x n 4 (middle b d c z).testBit

private theorem pushFour {r k : Nat} {u : Trace}
    (h : trace (steps x k) n k=u) (d : Window x n 4 r.testBit) :
    Window (steps x k) n 4 (Repeat.manyBits u r%16).testBit := by
  intro j l
  change drop (steps x k) n j=(Repeat.manyBits u r%2^4).testBit j
  have v := fillLocalMany (x:=drop x n) (y:=r.testBit) d u j l
  rw [Repeat.before,h,v,Repeat.many_ok,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]

theorem markWire (m : Mark x n (register a)) (d₀ : Window x n 4 (placed b d c).testBit) :
    Wire (steps x 5) n a b d c a := by
  obtain ⟨u,f⟩ := Live.split (x:=x) (n:=n) (u:=input a) (a:=rest a)
    (by unfold input rest;rw [List.reverse_reverse,List.take_append_drop];exact m.future)
  rw [At,show (input a).length=5 by cases a <;> rfl] at u
  rw [show (input a).length=5 by cases a <;> rfl] at f
  have h : middle b d c a=step5 a b d c := by
    cases a <;> cases b <;> cases d <;> cases c <;> decide +kernel
  refine ⟨f,?_⟩
  rw [h]
  exact pushFour u d₀

theorem State.wire (hn : 2≤n) (h : State x n i b d c) :
    let a := decide (0<i)
    Wire (steps x 18) (n+20) a b d c a := by
  obtain ⟨m,t⟩ := h.start hn
  rw [show 18=13+5 by decide,steps_add]
  exact markWire m t

theorem Wire.pin (h : Wire x n a b d c z) : x n=z := by
  have g := h.bits 0 (by decide)
  rw [Nat.add_zero] at g
  rw [g]
  cases z <;> cases b <;> cases d <;> cases c <;> decide +kernel

theorem Wire.assign (hn : 2≤n) (h : Wire x n a b d c z) (y : Bool) :
    Wire (RingScan.replace x n y) n a b d c y := by
  have g : ∀j<n,x j=RingScan.replace x n y j := fun _ l => (if_neg (Nat.ne_of_lt l)).symm
  refine ⟨Race.Guard.agree hn h.future g,?_⟩
  have e : ∀b d c z y : Bool, ∀r : Fin 4, (if r.val=0 then y else
      (middle b d c z).testBit r.val)=(middle b d c y).testBit r.val := by decide +kernel
  intro j l
  simp only [RingScan.replace,show (n+j=n)=(j=0) by simp,h.bits j l]
  exact e b d c z y ⟨j,l⟩

theorem Wire.arrive (h : Wire x n a b d c z) :
    Window (steps x 3) n 4 (out a b d c z).testBit := by
  have u := (Live.split (x:=x) (n:=n) (u:=final a) (a:=(rest a).drop 3)
    (by unfold final;rw [List.reverse_reverse,List.take_append_drop];exact h.future)).1
  rw [At,show (final a).length=3 by cases a <;> rfl] at u
  exact pushFour u h.bits

end Port

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
