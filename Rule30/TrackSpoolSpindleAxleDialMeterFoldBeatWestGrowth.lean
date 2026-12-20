import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestCausal

/-!
Track a known prefix of left-moving rays. A high final cell
determines the next ray in a single tick for every continuation.
The growth computation records only facts true for every suffix.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Carrier (ray)
open Packet (Has)
set_option maxRecDepth 6000
set_option maxHeartbeats 2800000

abbrev Block := Nat × Nat
def Known (x : Row) (p : Block) := Has x 15 p.1 p.2

def raised (i : Nat) (p : Block) : Block :=
  let z := Plan.Packed.join 1 2 (wireBit i) p.2
  let w := p.1 + (z.testBit (p.1+1)).toNat
  (w, Plan.Packed.update 1 z % (2^w))

def grow (p : Block) : Nat → Block
  | 0 => p
  | i+1 => raised i (grow p i)

variable {x : Row} {p : Block} {t n k s i : Nat} {b : Bool}

theorem rise (c : Has (ray x t) 13 2 (wireBit i)) (h : Known (ray x t) p) :
    Known (ray x (t+1)) (raised i p) := by
  let z := Plan.Packed.join 1 2 (wireBit i) p.2
  have f : Has (ray x t) 13 (2+p.1) z := c.append h
  intro k hk
  dsimp only [raised] at hk ⊢
  rw [Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and,Carrier.advance]
  have q : k≤p.1 := by
    have r : (z.testBit (p.1+1)).toNat≤1 := by cases z.testBit (p.1+1)<;>decide
    change k<p.1+(z.testBit (p.1+1)).toNat at hk
    omega
  have g := Plan.Packed.update_bit (L:=1) (j:=0) (i:=k) z
  simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] at g
  rw [g,f k (by omega),f (k+1) (by omega),show (15:Int)+↑k-2=13+↑k by omega,
    show (15:Int)+↑k-1=13+↑(k+1:Nat) by omega]
  by_cases l : k<p.1
  · rw [f (k+2) (by omega),show (15:Int)+↑k=13+↑(k+2:Nat) by omega]
  have a : z.testBit (p.1+1)=true := by
    change k<p.1+(z.testBit (p.1+1)).toNat at hk
    cases g : z.testBit (p.1+1)
    · rw [g] at hk; simp at hk;omega
    rfl
  rw [f _ (by omega)] at a
  rw [show k=p.1 by omega,a]
  simp [localRule]

theorem Released.growth (h : Released x t b) (a : 4∣s) (p0 : Known (ray x (t+s)) p)
    (i : Nat) : Known (ray x (t+s+i)) (grow p i) := by
  induction i with
  | zero => exact p0
  | succ i ih =>
    have c := h.clock (s+i)
    rw [←Nat.add_assoc,show wireBit (s+i)=wireBit i by
      unfold wireBit;rw [show (s+i)%4=i%4 by omega]] at c
    rw [←Nat.add_assoc,grow]
    exact rise c ih

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
