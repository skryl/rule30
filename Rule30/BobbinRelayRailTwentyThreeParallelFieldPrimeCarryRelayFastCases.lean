import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFastParallel

/-!
Each input column corresponds to a length-five choice or its two-trit prefix. The masks describe which of the two short and three middle trit strings occurs in each column.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 2048

namespace Field.Shield.Fast
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Pair Pair.Prime
open Pair.Trio.Logic (Prefix)

variable {x y s : Tape} {n i j k m l t : Nat} {u v : Trace} {b d : Bool}

open Columns

def sweep (u : Trace) := walk u (raw true).testBit 20

private def every : Nat → (Trace → Bool) → Bool
  | 0, p => p []
  | n+1, p =>
    every n (fun u => p (.cold::u)) &&
    every n (fun u => p (.warm::u)) &&
    every n (fun u => p (.hot::u))

private theorem check {p : Trace → Bool} (h : every n p=true) (a : u.length=n) :
    p u=true := by
  induction n generalizing p u with
  | zero => rw [List.length_eq_zero_iff.mp a];exact h
  | succ n ih =>
    rw [every,Bool.and_eq_true,Bool.and_eq_true] at h
    cases u with
    | nil => simp at a
    | cons q u =>
      rw [List.length_cons,Nat.succ.injEq] at a
      cases q
      · exact ih (p:=fun u => p (.cold::u)) h.1.1 a
      · exact ih (p:=fun u => p (.warm::u)) h.1.2 a
      · exact ih (p:=fun u => p (.hot::u)) h.2 a


def choices : Band := [
  (0x4924924924924924924924924924924924924924924924924924924924924,
   0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6),
  (0x70381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0,
   0x7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8),
  (0x7fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000,
   0x7fffe00ffffc01ffff803ffff007fffe00ffffc01ffff803ffff007fffe00),
  (0x7ffffff00000000000003ffffff80000000000001ffffffc0000000000000,
   0x7ffffffffffffe0000003fffffffffffff0000001fffffffffffff8000000),
  (0x7fffffffffffffffffffc0000000000000000000000000000000000000000,
   0x7fffffffffffffffffffffffffffffffffffffffe00000000000000000000)]

def idx : Trace → Nat
  | [] => 0
  | q::u => (match q with | .cold => 0 | .warm => 1 | .hot => 2) + 3*idx u

private def covers (k : Nat) := every k (fun u => decide (idx u<243) &&
    (column (idx u) (choices.take k) == u))

private theorem cover (a : u.length=k) (h : covers k=true) :
    ∃i,i<243 ∧ column i (choices.take k)=u := by
  have q := check h a
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at q
  exact ⟨_,q⟩

theorem five_cases (a : u.length=5) : ∃i,i<243 ∧ column i choices=u :=
  cover a (by decide +kernel)

theorem two_cases (a : u.length=2) : ∃i,i<243 ∧ column i (choices.take 2)=u :=
  cover a (by decide +kernel)

def short (b : Bool) := if b then digits "02210" else digits "02221"
def middle : Fin 3 → Trace
  | 0 => digits "0221022100"
  | 1 => digits "0221022102"
  | _ => digits "0221022120"

def front : Nat := 0x1389006e77200dcee40189c480373b9006e77200c4e2401b9dc80373b9006
def back (b : Bool) : Nat := if b then
    0x804920100924d26934804926900924d268341a40201348040269349a4d2
  else 0xc06000180c00000000c06030000c06000180c06030180006030000000030
def side (b : Bool) : Nat := if b then
    0x7c5a04cf8b42db21004b7e240067c4812d9180a5bf168033e2d096c84012d
  else 0x73b0db7e761bfffedb73f9d86dbf3b0dffe761b9fcec36df9d86ffffb6dcf

theorem front_ok :
    Columns.run choices 20=branch front (fixed (short true)) (fixed (short false)) := by
  decide +kernel

theorem back_ok (b : Bool) :
    Columns.run (fixed (short b)++choices) 20=
      branch (back b) (fixed (middle 0)) (branch (side b) (fixed (middle 1)) (fixed (middle 2))) := by
  cases b <;> decide +kernel

theorem final_ok (i : Fin 3) :
    Columns.run (fixed (middle i)++choices.take 2) 20=fixed history := by
  decide +revert +kernel

end Field.Shield.Fast
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
