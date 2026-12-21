import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialDegreeChain

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A short recurrent register with five independent cells. Every two Q
pulses the same cells return all five updates on the same orbit. One
coordinate is an unsigned Toffoli target. Two outputs give a full
adder with an active-low third input when both targets start low.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Adder

structure Data where
  a : Bool
  t : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq, Repr

def sum (a t b : Bool) := a ^^ t ^^ b
def carryBit (a t b : Bool) := (a && t) || (a && b) || (t && b)

def update (z : Data) : Data :=
  ⟨!z.a, z.t ^^ z.a, sum z.a z.t (!z.b), z.c ^^ (z.a && z.b),
     z.d ^^ carryBit z.a z.t (!z.b) ^^ (z.c && z.a && (!z.t))⟩

def packed (z : Data) :=
  128*z.a.toNat+1024*z.t.toNat+2048*z.b.toNat+4096*z.c.toNat+8192*z.d.toNat

def image (z : Data) (r : Nat) :=
  if r=7 then z.a else if r=10 then z.t else if r=11 then z.b else if r=12 then z.c
  else if r=13 then z.d else false

def Holds (s : Tape) (z : Data) := ∀r<14,s r=image z r

theorem word (z : Data) (r : Nat) (hr : r<14) : (packed z).testBit r=image z r := by
  have e : ∀a b c d f : Bool,∀r : Fin 14,
      (packed ⟨a,b,c,d,f⟩).testBit r=image ⟨a,b,c,d,f⟩ r := by decide +kernel
  exact e z.a z.t z.b z.c z.d ⟨r,hr⟩

theorem transfer (z : Data) :
    Repeat.manyBits (stack 2) (packed z) % 2^14=packed (update z) := by
  have e : ∀a b c d f : Bool,
      Repeat.manyBits (stack 2) (packed ⟨a,b,c,d,f⟩) % 2^14=packed (update ⟨a,b,c,d,f⟩) := by
    decide +kernel
  exact e _ _ _ _ _

theorem advance {z : Data} (h : Holds s z) : Holds (applyAt quick 2 s) (update z) := by
  intro r hr
  have e : ∀j<14,s j=(packed z).testBit j := fun j l => (h _ l).trans (word _ j l).symm
  change fillTrace (stack 2) s r=_
  rw [fillLocalMany e _ _ hr,Repeat.many_ok,←word _ _ hr,←transfer,
    Nat.testBit_mod_two_pow,decide_eq_true hr,Bool.true_and]

def iter : Nat → Data → Data
  | 0,z => z
  | i+1,z => update (iter i z)

theorem running {z : Data} (h : Holds s z) (i : Nat) :
    Holds (applyAt quick (2*i) s) (iter i z) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Nat.mul_succ,Nat.add_comm,shift,iter]
    exact advance ih

theorem incoming {z : Data} (h : Feeds quick x n j) (d : Holds (drop x n) z) (e : 2*i≤j) :
    Holds (drop (steps x (24*i)) n) (iter i z) := by
  rw [show 24*i=time quick (2*i) by change 24*i=12*(2*i);omega,arrive h e rfl]
  exact running d i

theorem physical (z : Data) (i r : Nat) (h : r<14) :
    Rule30.run (Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.board (image z))
      (24*i) (-↑r+↑(24*i : Nat))=image (iter i z) r := by
  rw [show 24*i=12*(2*i) by omega,Wire.project]
  exact running (s:=image z) (z:=z) (fun _ _=>rfl) i r h

theorem sumCarry (a t b : Bool) :
    let z := update ⟨a,t,b,false,false⟩
    (z.b,z.d)=(sum a t (!b),carryBit a t (!b)) := by
  decide +revert

end Adder

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
