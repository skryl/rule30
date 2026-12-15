import Rule30.DoubleTapeProbeTravel

/-! Four physical states in a six-cell extension. On the positive
branch the two stored bits decrement modulo four every 64640 ticks.
The other four bits, the entire emitter and the reduced geometric
input are restored. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel
open Ruler Receiver.Wave.Dispatch
set_option Elab.async false

def Phase (x : Row) (a v : Nat) :=
  Fits x (-(a:Int)) a v ∧ ∀ j≥(0:Int), x j=seed false j

def Link (a v w : Nat) :=
  ∀ j<a, (evolve (v ||| (eastBlock false <<< a)) 3232).testBit j=w.testBit j

def combine (f : Nat → Nat) (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (f n <<< (w*n)) ||| combine f w n

variable {x : Row} {a v w : Nat}

/-- Independent 3232-tick cones packed side by side. Each lane
has its own complete stock suffix. -/
theorem parallel {base script low goal : Nat}
    (input : LowEq (script >>> base) (v ||| (eastBlock false <<< a)) (a+6475))
    (bits : LowEq (low >>> base) (mask a) a)
    (out : LowEq (goal >>> base) w a)
    (check : ((evolve script 3232) &&& low)=goal) : Link a v w := by
  let z : Row := fun i => script.testBit i.toNat
  have p : Packed z 0 script := by intro i;simp [z]
  have f : Fits z (base:Int) (a+6475) (v ||| (eastBlock false <<< a)) := by
    intro i hi
    have q := input.read i hi
    rw [Nat.testBit_shiftRight] at q
    rw [←Int.zero_add (base:Int),show 0+↑base+↑i=(0:Int)+↑(base+i:Nat) by omega,p,q]
  intro j hj
  have u := Receiver.Wave.Dispatch.read f 3232 j (by omega)
  rw [show ↑base+↑j=(0:Int)+↑(base+j:Nat) by omega,p.after] at u
  have b := bits.read j hj
  rw [Nat.testBit_shiftRight,show mask a=Rule30.Plan.Packed.ones a by rfl,
    Rule30.Plan.Packed.ones_bit,decide_eq_true hj] at b
  have o := out.read j hj
  rw [Nat.testBit_shiftRight,←check,Nat.testBit_and,b,Bool.and_true] at o
  exact u.symm.trans o

theorem Phase.jump (h : Phase x a v) (lt : v<2^a) (e : Link a v w) :
    Phase (frame x 3232) a w := by
  have b : Fits x (-(a:Int)+↑a) (11+2*3232) (eastBlock false) := by
    rw [show -(a:Int)+↑a=(0:Int) by omega]
    intro j hi
    exact (h.2 _ (by omega)).trans (eastBlock.fits false j hi)
  have f := h.1.join b lt
  refine ⟨?_,fun j lo => (Ruler.same h.2 _ j lo).trans (seed.short false _ lo)⟩
  intro j hi
  exact (Receiver.Wave.Dispatch.read f 3232 j (by omega)).trans (e j hi)

abbrev Digit := Fin 4
def pred (d : Digit) : Digit := d+3
def word (d : Digit) := 60+2*(d.val%2)+d.val/2
def raw (i : Fin 16) := [252,74,129,10,255,72,131,8,253,75,128,11,254,73,130,9][i.val]!
def initial (d : Digit) : Fin 16 := [0,12,8,4][d.val]!

private def state (i : Nat) := raw ⟨i%16,by omega⟩
private def script := combine (fun i => state i ||| (eastBlock false <<< 8)) 6483 16
private def low := combine (fun _ => 255) 6483 16
private def goal := combine (fun i => state (i+1)) 6483 16
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem packed : ((evolve script 3232) &&& low)=goal := by
  decide +kernel

private theorem chain (i : Fin 16) : Link 8 (raw i) (raw (i+1)) := by
  apply parallel (base:=6483*i.val) _ _ _ packed <;> decide +revert +kernel

def orbit (i : Fin 16) : Nat → Fin 16
  | 0 => i
  | n+1 => orbit i n + 1

theorem Phase.travel {i : Fin 16} (h : Phase x 8 (raw i)) (n : Nat) :
    Phase (frame x (3232*n)) 8 (raw (orbit i n)) := by
  induction n with
  | zero => simpa [Ruler.origin,orbit] using h
  | succ n ih =>
    rw [Nat.mul_succ,Ruler.add,orbit]
    exact ih.jump ((show ∀ k : Fin 16, raw k<2^8 by decide +kernel) _) (chain _)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel
