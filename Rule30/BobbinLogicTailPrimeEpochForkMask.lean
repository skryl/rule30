import Rule30.BobbinLogicTailPrimeEpochForkWind

/-!
Local forward certificates with unknown eastern cells. A high OR
input suffices to know the OR, even with the other input unknown.
One mask records proven values. Digits outside the mask have no
assumed value and remain free in the physical statement.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


structure Band where
  mask : Nat
  bits : Nat

def feed (v : Nat) (w : Nat) := (w <<< 2) ||| (v &&& 3)
def ready (b : Band) := feed 3 b.mask
def signal (t : Nat) (b : Band) := feed (phase (pos t) >>> 34) b.bits

def next (t : Nat) (b : Band) : Band :=
  let k := ready b
  let v := signal t b
  let y := k &&& v
  ⟨k &&& (((k >>> 1) &&& (k >>> 2)) ||| (y >>> 1) ||| (y >>> 2)),
    v ^^^ ((v >>> 1) ||| (v >>> 2))⟩

structure Fits (x : Row) (t : Nat) (b : Band) : Prop where
  west : Agree (-1) x (ray stock t)
  known : ∀j : Nat,b.mask.testBit j=true → x j=b.bits.testBit j

variable {x : Row} {t : Nat} {b : Band}

private theorem fed (v w j : Nat) :
    (feed v w).testBit (j+2)=w.testBit j := by
  have d : (3:Nat).testBit (j+2)=false := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (by decide : 3<2^2)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [feed,Nat.testBit_or,Nat.testBit_and,d,Nat.testBit_shiftLeft]
  simp [show j+2≥2 by omega]

private theorem first (v w : Nat) : (feed v w).testBit 0=v.testBit 0 := by
  rw [feed,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft]
  simp

private theorem second (v w : Nat) : (feed v w).testBit 1=v.testBit 1 := by
  rw [feed,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft]
  simp [show (3:Nat).testBit 1=true by decide]

theorem Fits.input (h : Fits x t b) (j : Nat)
    (e : (ready b).testBit j=true) : x (↑j-2)=(signal t b).testBit j := by
  match j with
  | 0 =>
    rw [h.west _ (by omega),run,wind,signal,first,Nat.testBit_shiftRight];rfl
  | 1 =>
    rw [h.west _ (by omega),run,wind,signal,second,Nat.testBit_shiftRight];rfl
  | j+2 =>
    rw [ready,fed] at e
    rw [signal,fed,show (↑(j+2:Nat):Int)-2=↑j by omega,h.known j e]

private theorem orValue (k l u v a b : Bool)
    (s : ((k && l) || (k && u) || (l && v))=true)
    (p : k=true → a=u) (q : l=true → b=v) : (a || b)=(u || v) := by
  decide +revert +kernel

theorem Fits.step (h : Fits x t b) : Fits (ray x 1) (t+1) (next t b) := by
  refine ⟨by rw [Carrier.add];exact h.west.after 1,?_⟩
  intro j l
  simp only [next,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,
    Bool.and_eq_true] at l
  have w := h.input j l.1
  have g := orValue _ _ _ _ _ _ l.2 (h.input (1+j)) (h.input (2+j))
  rw [show (↑(1+j:Nat):Int)-2=↑j-1 by omega,
      show (↑(2+j:Nat):Int)-2=↑j by omega] at g
  rw [Carrier.advance,Transit.Wake.start,localRule,w,g]
  simp only [next,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]

def motion (b : Band) : Nat → Band
  | 0 => b
  | n+1 => next n (motion b n)

theorem Fits.go (h : Fits x 0 b) (n : Nat) : Fits (ray x n) n (motion b n) := by
  induction n with
  | zero => rw [Transit.Wake.start];exact h
  | succ n ih => rw [Carrier.add];exact ih.step

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
