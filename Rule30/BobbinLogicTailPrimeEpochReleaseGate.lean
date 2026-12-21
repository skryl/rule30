import Rule30.BobbinLogicTailPrimeEpochCascadeLevels
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayReleaseWaveBoard

/-!
A two-bit address and independent target after the five-state marker.
Numbers are read least significant bit first, starting at the common
release boundary. Every cycle of the 48-tick clock changes the address,
and the eight marker ticks both select an address and write the target.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Indexed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open SixPulse Command Release
open Rule30.Pulse.Five (Formula)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

open Program.Stream

def prep := ((cycle48.take 41).drop 2).reverse
def body := (cycle48.drop 41 ++ cycle48.take 41).reverse
def elapsed (j : Nat) (s : Tape) := fillTrace (Twin.train body [] j) s
def contact (i : Nat) (s : Tape) := elapsed (i+8) (fillTrace prep s)
def result (i : Nat) (b : Bool) (s : Tape) :=
  fillTrace (gap b).reverse (contact i s)

def pos (i : Nat) : Fin 4 := ⟨i%4,by omega⟩
def raw (d : Fin 4) (y : Bool) : Nat := 19+32*d.val+128*y.toNat
def addr (u d : Fin 4) (b : Bool) := (u.val+8-d.val-2*b.toNat)%4
def write (u d : Fin 4) (b y : Bool) :=
  y ^^ d.val.testBit 0 ^^ decide (addr u d b=3)
def code (u d : Fin 4) (b y : Bool) :=
  18-2*b.toNat + 32*addr u d b + 128*(write u d b y).toNat

private def phaseWord (u d : Fin 4) (y : Bool) : Nat :=
  let w := [1,4,3,2,6,5,0,7,3,2,1,4,0,7,6,5][4*d.val+u.val]?.getD 0
  32*(w ^^^ (4*y.toNat))

private theorem init_ok : ∀ (d : Fin 4) (y : Bool),
    batch 8 1 prep (raw d y) = phaseWord 0 d y := by decide +kernel

private theorem repeat_ok : ∀ (u d : Fin 4) (y : Bool),
    batch 8 1 body (phaseWord u d y) = phaseWord (pos (u.val+1)) d y := by
  decide +kernel

private theorem marker_ok : ∀ (u d : Fin 4) (b y : Bool),
    batch 8 1 (gap b).reverse (phaseWord u d y) = code u d b y := by
  decide +kernel

variable {s : Tape} {d : Fin 4} {y : Bool}

private theorem raw_take (z : Nat) : take 8 0 z=z.testBit := by
  funext j
  simp only [take,Nat.mul_zero,Nat.zero_add]

private theorem run_ok (h : Same 8 s (raw d y).testBit) (j : Nat) :
    Same 8 (elapsed j (fillTrace prep s)) (phaseWord (pos j) d y).testBit := by
  induction j with
  | zero =>
    have t := batch_ok (by decide : 2≤8) (by decide : 0<1) prep (raw d y)
    rw [raw_take,raw_take,init_ok] at t
    exact (show Same 8 (fillTrace prep s) _ from fillLocalMany h prep).trans t.symm
  | succ j ih =>
    have t := batch_ok (by decide : 2≤8) (by decide : 0<1) body (phaseWord (pos j) d y)
    rw [raw_take,raw_take,repeat_ok,show pos ((pos j).val+1)=pos (j+1) by
      apply Fin.ext; simp only [pos]; omega] at t
    rw [elapsed,Twin.train,fill_append]
    exact (show Same 8 (fillTrace body _) _ from fillLocalMany ih body).trans t.symm

theorem action (h : Same 8 s (raw d y).testBit) (i : Nat) (b : Bool) :
    Same 8 (result i b s) (code (pos i) d b y).testBit := by
  have a := run_ok h (i+8)
  rw [show pos (i+8)=pos i by apply Fin.ext;simp only [pos];omega] at a
  have t := batch_ok (by decide : 2≤8) (by decide : 0<1) (gap b).reverse (phaseWord (pos i) d y)
  rw [raw_take,raw_take,marker_ok] at t
  exact (show Same 8 (result i b s) _ from fillLocalMany a (gap b).reverse).trans t.symm

end Field.Pair.Prime.Epoch.Half.Memory.Indexed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
