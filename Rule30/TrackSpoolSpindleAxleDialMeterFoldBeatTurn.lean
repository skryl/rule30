import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatDualRun

/-!
The NOR of two literal cells launches a stationary program and
selects the moving octet's transition rule. The same release mode
is reread throughout a train of arbitrary finite length.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn
open Ruler (frame)
open Packet (Has trit evolve agree)
open Zero (Pending)
open Guard.Octet (code Data output runReg)
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

def result (x y : Bool) := !(x || y)
def charge (n : Nat) (v : Bool) := 12+wait (128*n) v
def register (x y a : Bool) : Data :=
  if !a || (!x && !y) then (if y then 7 else 6)
  else if !x then 3 else if y then 1 else 0
def upper := 0x1c40710fc43f1c43f10fc43634648b8c5a2d126dcb988da7
def word (x y a : Bool) :=
  32*upper+16*(!x).toNat+8*(!y).toNat+4*a.toNat
def rotate (v : Nat) : Nat → Nat
  | 0 => v%2^53
  | k+1 => evolve (Plan.Packed.join 1 53 (rotate v k) (clock k)) 1 % (2^53)

theorem check : ∀x y a : Bool,
    let u := evolve (word x y a) 12
    agree 120 (u >>> 53) mask=true ∧ rotate u 102=Guard.Octet.code (!x) (!a) (register x y a) := by
  decide +kernel

variable {z : Row} {x y a v : Bool} {k n : Nat}

def Input (z : Row) (x y a : Bool) (n : Nat) (v : Bool) :=
  Has z 4 197 (word x y a) ∧ Pending z 201 (charge n v) true

theorem spin {u : Nat} (h : At z 201 n v) (p : Has z 4 53 u) (l : k≤102) :
    Has (frame z k) 4 53 (rotate u k) := by
  induction k with
  | zero =>
    rw [rotate,Ruler.origin]
    intro m e
    rw [Nat.testBit_mod_two_pow]
    simp only [e,decide_true,Bool.true_and]
    exact p m e
  | succ k ih =>
    have g := (ih (by omega)).append (m:=2) (b:=clock k) (h.drive (by unfold poll;omega))
    have q := Dial.advance (b:=53) g 1 (by decide)
    rw [←Ruler.add] at q
    intro m e
    rw [rotate,Nat.testBit_mod_two_pow]
    simp only [e,decide_true,Bool.true_and]
    exact q m e

theorem Input.ready (h : Input z x y a n v) :
    At (frame z 12) 201 (128*n) v ∧
    Has (frame (frame z 12) 102) 4 53 (Guard.Octet.code (!x) (!a) (register x y a)) := by
  obtain ⟨f,g⟩ := check x y a
  have u := Dial.advance (b:=173) h.1 12 (by decide)
  have c : At (frame z 12) 201 (128*n) v := by
    refine ⟨?_,h.2.wait (T:=12) (by decide)⟩
    have e : Has (frame z 12) (201-144) 120 (evolve (word x y a) 12 >>> 53) := by
      intro i r
      rw [Nat.testBit_shiftRight,u _ (by omega),show (4:Int)+↑(53+i:Nat)=201-144+↑i by omega]
    exact e.replace (Nat.le_refl _) f
  refine ⟨c,?_⟩
  rw [←g]
  exact spin c (fun i r=>u i (by omega)) (Nat.le_refl _)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn
