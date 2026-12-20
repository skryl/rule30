import Rule30.BobbinRelayRailTwentyThreeParallelFieldStream

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Addition over two arbitrary streams, with a single initial carry pin.
Both their installed operand bits and all computed answers are literal
Rule 30 sites. The arithmetic identity holds at every prefix length.
-/

namespace Field
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def carries (c : Bool) (a b : Bits) : Nat → Bool
  | 0 => c
  | j+1 => Parallel.carry (carries c a b j) (a j) (b j)

def out (c : Bool) (a b : Bits) (j : Nat) := sum (carries c a b j) (a j) (b j)

def point (x : Row) (j : Nat) := Rule30.run x (444*j+351) (-172-216*↑j)
def monitor (x : Row) (j : Nat) := Rule30.run x (444*j+6) (-9-216*↑j)

variable (c : Bool) (a b : Bits)

theorem atStage (j : Nat) :
    Mark (steps (input c a b) (444*j)) (16+660*j) (register (carries c a b j)) ∧
    drop (steps (input c a b) (444*j)) (16+660*j)=feed a b j := by
  induction j with
  | zero => exact boot c a b
  | succ j ih =>
    obtain ⟨_,t,e⟩ := stage (by omega) ih.1 (ih.2.trans (expose _ _ _)) (stable _ _ _)
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,steps_add,carries]
    exact ⟨t,e⟩

theorem tick (j : Nat) :
    point (row (input c a b)) j=out c a b j ∧
    monitor (row (input c a b)) j=carries c a b j := by
  obtain ⟨m,d⟩ := atStage c a b j
  have g := (stage (by omega) m (d.trans (expose _ _ _)) (stable _ _ _)).1
  rw [show 16+660*j=15+660*j+1 by omega] at m
  have z := stored m
  rw [←steps_add,←run_eq] at g z
  simp only [atTime,Cascade.frame,Int.zero_add] at g z
  rw [point,monitor,show (-172:Int)-216*↑j=↑(444*j+351:Nat)-↑(16+660*j+507:Nat) by omega,
      show (-9:Int)-216*↑j=↑(444*j+6:Nat)-↑(15+660*j:Nat) by omega]
  exact ⟨g,z⟩

theorem atZero (j i : Nat) (l : i<660) :
    input c a b (16+660*j+i)=prefixTape (record (a j) (b j)) empty i := by
  rw [Nat.add_assoc]
  change drop (input c a b) 16 (660*j+i)=_
  rw [(boot _ _ _).2,feed,show 0+(660*j+i)/660=j by omega,show (660*j+i)%660=i by omega]

theorem leftField (j i : Nat) (l : i<240) :
    input c a b (16+660*j+i)=prefixTape (first (a j)) empty i := by
  rw [atZero _ _ _ _ _ (by omega),record,pack,pack]
  exact early _ _ _ _ (by rw [(spans (a j) false).1];omega)

theorem rightField (j i : Nat) (l : i<268) :
    input c a b (16+660*j+(240+i))=prefixTape (second (b j)) empty i := by
  rw [atZero _ _ _ _ _ (by omega),record,pack,pack,←(spans (a j) false).1,late]
  exact early _ _ _ _ (by rw [(spans false (b j)).2.1];omega)

theorem pins (j : Nat) : input c a b (16+660*j+160)=a j ∧
    input c a b (16+660*j+261)=b j := by
  rw [leftField _ _ _ _ _ (by decide),show 261=240+21 by decide,
      rightField _ _ _ _ _ (by decide)]
  generalize a j=v
  generalize b j=w
  cases v <;> cases w <;> decide +kernel

def number (f : Bits) : Nat → Nat
  | 0 => 0
  | j+1 => number f j+2^j*(f j).toNat

theorem arithmetic (k : Nat) :
    let x := row (input c a b)
    c.toNat+number a k+number b k=
      number (point x) k+2^k*(monitor x k).toNat := by
  dsimp only
  induction k with
  | zero => simp [number,(tick c a b 0).2,carries]
  | succ j ih =>
    rw [(tick c a b j).2] at ih
    rw [number,number,number,(tick c a b j).1,(tick c a b (j+1)).2,carries,
      Nat.pow_succ,Nat.mul_assoc (2^j)]
    have t := congrArg (fun z => 2^j*z) (Ripple.equation (carries c a b j) (a j) (b j))
    dsimp only at t
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at t
    unfold out
    omega

end Field

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
