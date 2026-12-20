import Rule30.GridRevisitVisitDispatchLane
import Rule30.BobbinRelayRailTwentyThreeParallelSocket

/-!
The low 36 rays return after 32768 pulses. A packed run of 64 pulses on each of 512 starting lanes verifies the rotation. The phase test below uses only 16 further pulses.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Dispatch

set_option exponentiation.threshold 24576

def page (i : Fin 512) := sample36 seeds i
def index (k : Nat) : Fin 512 := ⟨k%512,by omega⟩

def batch : Nat → Nat
  | 0 => seeds
  | k+1 => driveMany history (batch k)

def rot := (seeds >>> 40) ||| (block seeds 0 <<< 20440)

theorem period : batch 64=rot := by decide +kernel

def Holds (i : Fin 512) (x : Tape) := ∀ j<36, x j=(page i).testBit j

variable {x : Tape} {i : Fin 512}

theorem Holds.enter (h : Holds i x) : Lane seeds i x := by
  have e : ∀i : Fin 512, block seeds i=page i <<< 2 := by decide +kernel
  intro j l
  rw [fromBlock (e i) l]
  match j with
  | 0 | 1 => rfl
  | j+2 => rw [pad,Nat.add_sub_cancel,h j (by omega),decide_eq_true (by omega : j+2≥2)];rfl

theorem Holds.sweep (h : Holds i x) (j : Nat) :
    Lane (batch j) i (fillTrace (stack j) x) := by
  induction j with
  | zero => exact h.enter
  | succ j ih =>
    rw [show stack (j+1)=history++stack j from rfl,fill_append]
    exact ih.all history

theorem Holds.rotate (h : Holds i x) : Holds (index (i.val+1)) (fillTrace (stack 64) x) := by
  have f : ∀i : Fin 512,block rot i=page (index (i.val+1)) <<< 2 := by decide +kernel
  have w := h.sweep 64
  rw [period] at w
  intro j l
  have r := w (j+2) (by omega)
  rw [fromBlock (f i) (by omega),Nat.add_sub_cancel,decide_eq_true (by omega : j+2≥2)] at r
  exact r.symm

theorem grid (k : Nat) : Holds (index k) (side 3 true (64*k)) := by
  induction k with
  | zero =>
    have e : ∀j : Fin 36,Visit.seed 3 true j=(page (index 0)).testBit j.val := by decide +kernel
    exact fun j l => e ⟨j,l⟩
  | succ k ih =>
    rw [Nat.mul_succ,←add,show index (k+1)=index ((index k).val+1) by
      apply Fin.ext;unfold index;simp only;omega]
    exact ih.rotate

def which (s : Bool) : Nat := if s then 272 else 2375
def epoch (s b d : Bool) := which s+8192*b.toNat+16384*d.toNat

def top (s b d : Bool) : Nat :=
  let v := if s then (if b then 0x14 else 0x18) else (if b then 0x1a else 0x06)
  if d then v ^^^ 16 else v

def code36 (s b d : Bool) : Nat :=
  (if s then 0x6d4fb117 else 0x6d4f9903) ||| (top s b d <<< 31)

def piece (s b d : Bool) :=
  Repeat.manyBits (Logic.lead 10)
    (Repeat.manyBits (stack (epoch s b d%64)) (page (index (epoch s b d / 64))))

theorem arrived (s b d : Bool) : piece s b d % 2^36=code36 s b d := by
  cases s <;> cases b <;> cases d <;> decide +kernel

theorem emitted (s b d : Bool) : (code36 s b d).testBit 13=s ∧
    (∀r : Fin 17, (code36 s b d).testBit (14+r.val)=(Socket.code .direct).testBit r.val) ∧
    (∀r : Fin 5, (code36 s b d).testBit (31+r.val)=(top s b d).testBit r.val) := by
  cases s <;> cases b <;> cases d <;> decide +kernel

end Dispatch

end Rule30.Grid.Revisit.Visit
