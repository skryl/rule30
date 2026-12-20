import Rule30.TrackSpoolSpindleAxleDialMeterFoldParityGate

/-!
Add a single western ray. It doubles the period to 256 epochs,
exposing the next actual count bit. The normalized trit and the
two data bits interact to perform a conditional binary decrement.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Parity.Borrow
open Packet (Has trit agree evolve)
open Weighted (chunk)
open Ruler (frame)
set_option maxHeartbeats 4200000
set_option maxRecDepth 9200

def upper (k : Nat) := decide (2≤k%4)
def highTrace := 0xeabeeba398f39bbcee2c9e26e364b5b01541145c670c644311d361d91c9b4a4f
def value (h p : Bool) := 2*h.toNat+p.toNat
def pack (h p : Bool) := 2*part p+(!h).toNat
def turn (k : Nat) := 2*Parity.turn k+(highTrace.testBit (k%256)).toNat
def roll (v : Nat) : Nat → Nat
  | 0 => v
  | k+1 => evolve (Plan.Packed.join 1 32 (roll v k) (clock (6+k))) 1 % (2^32)
def old (h p l v e : Bool) :=
  Plan.Packed.join 1 32 (pack h p) (phase l v) ^^^ (2^40*e.toNat)
def borrow (p a : Bool) := !p && a
def moved (h p a : Bool) := h ^^ borrow p a

theorem check : ∀k : Fin 256,roll (turn k.val) 96=turn (k.val+1) := by decide +kernel

theorem returns (k : Nat) : roll (turn k) 96=turn (k+1) := by
  have h := check ⟨k%256,by omega⟩
  simpa only [turn,Parity.turn,Nat.mod_mod,show (k%256+1)%256=(k+1)%256 by omega,
    show (k%256)%128=k%128 by omega,show (k%256+1)%128=(k+1)%128 by omega] using h

theorem period (k : Nat) : turn (64*k)=pack (upper k) (parity k) := by
  rw [turn,half,pack]
  have g : ∀t : Fin 4,
      highTrace.testBit (64*t.val)=(!decide (2≤t.val)) := by decide +kernel
  rw [show 64*k%256=64*(k%4) by omega,g ⟨k%4,by omega⟩]
  rfl

theorem digits (k : Nat) : value (upper k) (parity k)=k%4 := by
  have g : ∀i : Fin 4,value (upper i.val) (parity i.val)=i.val := by decide +kernel
  simpa only [upper,parity,Nat.mod_mod,show (k%4)%2=k%2 by omega] using g ⟨k%4,by omega⟩

theorem sub : ∀h p a : Bool,
    value (moved h p a) (p ^^ a)=(value h p+4-a.toNat)%4 := by decide +kernel

theorem table : ∀h p l v e : Bool,
    let z := old h p l v e
    let a := live l v ^^ e
    let u := chunk 48 z 5
    let w := chunk 48 z 7
    let r := chunk 48 z 8
    19≤u.1 ∧ (evolve u.2 1).testBit 0=h ∧ (evolve u.2 1).testBit 9=p ∧
    (evolve u.2 1).testBit 16=a ∧
    12≤w.1 ∧ (evolve w.2 2).testBit 7=(p ^^ a) ∧
    7≤r.1 ∧ r.2.testBit 4=borrow p a ∧ (evolve r.2 3).testBit 0=moved h p a ∧
    (a=true → (evolve (r.2 ^^^ 16) 3).testBit 0=(!moved h p a)) := by
  decide +kernel

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Parity.Borrow
