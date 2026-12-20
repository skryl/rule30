import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteMixedClean

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One common 20-ray periodic exterior in the same absolute phase. Padding is part of the arbitrary continuation. It is never interpreted as an instruction.
-/

namespace Field.Write.Mixed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Grid.Revisit.Visit.Quad.Pulse (writeC)
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Switch (op)

variable {x y s : Tape} {n i j k q t r : Nat} {b c d sub : Bool}

def extra (p : Program) := (12-cost p%12)%12
def pad (p : Program) := (20-widthOf p%20)%20

def stock (p : Program) :=
  Rec.concat (fun _ => false) (pad p)
    (Repeat.unscan (history.take (extra p)) Ripple.tail)

def initial (p : Program) (b : Bool) := seed p b (stock p)
def cut (p : Program) := 16+(widthOf p+(pad p+20*extra p+20*cost p))

theorem phase (p : Program) : cut p%20=16 ∧ (extra p+cost p)%12=0 := by
  unfold cut pad extra
  omega

theorem fixed (p : Program) (b : Bool) : drop (initial p b) (cut p)=Ripple.tail := by
  have e : Clean Ripple.tail 0 0 := by
    rw [Clean]
    funext i
    rw [drop,Nat.zero_add]
    rfl
  have g := ((e.scan (history.take (extra p))).put (fun _ => false) (pad p)).script p
  rw [List.length_take,show history.length=12 from rfl,
    Nat.min_eq_left (by unfold extra;omega),Nat.zero_add,Nat.zero_add,Clean] at g
  rw [Ripple.wheel,(phase p).2] at g
  rw [initial,seed,Machine.Fixed.supply,cut,Rec.split,Rec.tail]
  exact g

theorem literal (p : Program) (b : Bool) (h : valid p b.toNat) :
    let y := steps (initial p b) (cost p)
    Tally.Holds y (16+widthOf p) (result p b.toNat) ∧ drop y (16+widthOf p)=stock p :=
  run p b _ h

theorem sameInput (p : Program) (b : Bool) (i : Nat) :
    initial p b i=if i=9 then b else initial p false i :=
  independent p b _ i

end Field.Write.Mixed

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
