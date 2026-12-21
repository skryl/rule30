import Rule30.ComplexityThirtyPulse
import Rule30.ComplexityHorizonDivide

/-!
A four-bit register clocked by copies of a fourteen-ray field. Every
sixteen visits the leading 1506 trits and the unused field are restored.
The register and an early wrap pulse are sampled directly on the
unmodified orbit. The finite prefix was found with an adaptive search.
The proof uses only those supplied bits and a periodic continuation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Rotor
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter Horizon

set_option Elab.async false
set_option maxHeartbeats 36000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

def stock : Tape := Stage.periodic 14 (0x3e28:Nat).testBit

theorem wind : Stable stock := by
  have e : stock=place 0 stock := (Stage.fixed (l:=14) (0x3e28:Nat).testBit 1).symm
  unfold Stable
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [e,passive,place,place,Rec.concat,Rec.concat]
    split
    · rfl
    exact ih _ (by have e : rays 0=14 := rfl;omega)

def bits (n : Nat) := 0x3e28 * ((2^(14*n)-1)/(2^14-1))

def seed : Nat :=
  0xf8a1cde9270cd89c35828fb5c6702e33489c375578706a729c7901f7b24872b2659f3a1704043662474307ac239efc1ac89dfcf331c085cc11ee1397e63d433038f653e0e4d14328d2d8be0a7abef7396d8005fe542e5d8e604c0c930f4f55c549ce8be9428e0cf221425140be15e338a458cb30acd29a6c1594b4afb5b1b9d5e657fdc3dc92dd72658f30758445d611696b2956eeec692d145a20bbe27bdcf2c6ecf7be7384e686272211724f7a9e7d3f1689c7676c8278c88531b32bb23721214962538270f3672e029f6be9e96f074e912084ddd879c98f0622a2c3169717ba43af46d14e3d846d572cf85744054f5b2bc7cbc720aa04906b02903567a0211da615002b08cd3a85bc57d04ebee9180cd1e778f8285954f295fb86f92ff695fdda728a4ede23426ae54f3dba4483d2f65d79a871f01266ac94413eee581957ae1b0314b0413578147a716ee07e1bf500cfd6e609b125ff1551a01142eaee9fb1e7b882557981e2952123c7613effae5dd75a5975b0f0d9e

def signal : Nat :=
  0x3d3777f7774ddddddddddd0f433743370f4f703743d3d3d33f4cc0dfdcfd3fdc37f73fdccfddddddfd3374f4f4cc3777733dc37dc377ddfd33f773f4cccccccddddcccc377773370f7333333740df773ddd00f4f4f4f7333743370f40cdc37777777dddddcc37d3f4ccccddd3d3f4df77774dd0cdcf4df70f70cf777f4cc0f77ddccccccccccdc33dddf4ff73377f4cc0f77d3d3ddf7774f4f4dcfddc3733330cdd3dd0df77d3dddccf4f4cc0f7740df4ccccc0f77d3fdccdccf4337dc33d3777f77f733f773d3d0f70f4dccfddddd373033330dddd374333733dddddd3ddff7770ddddd0ccc377f7774f7773fdccdc33f733374df703d33f70df773fdccf4f40df70dfd3374f777dd3d3ddddddddddddcfdddf73d3d0cdd0cdd0cccc33ddcf4df4df770f4fd3dcfdddd3fd3303dd0df4fff70df70df703dc37dc37d37433333333d0cccccdd3733f77774dccf7774dff77777777f4ccc333d3d3d3d3d3fdc37333dc37f70dccddf73d3377dc37ddcfdd3d3dd0f733303dc3

def start := Rec.concat seed.testBit 3012 stock
def board := RingScan.row start

structure Ready (x : Tape) (n : Nat) : Prop where
  seen : Horizon.Seen x n 1506 signal
  field : drop x n=stock

theorem boot : Ready start 3012 := by
  have e : closing 1506 3012 seed signal=true := by decide +kernel
  have w : Window start 0 3012 seed.testBit := by
    intro i hi
    rw [start,Rec.concat,Nat.zero_add,if_pos hi]
  exact ⟨open_end w e,Rec.tail _ _ _⟩

variable {x : Tape} {n : Nat}

theorem windows (r : Ready x n) :
    Window x n 224 (bits 16).testBit ∧ Window x n 1092 (bits 78).testBit := by
  have e : ∀j : Fin 224, stock j.val=(bits 16).testBit j.val := by decide +kernel
  have f : ∀j : Fin 1092, stock j.val=(bits 78).testBit j.val := by decide +kernel
  exact ⟨fun j hj => (congrFun r.field j).trans (e ⟨j,hj⟩),
    fun j hj => (congrFun r.field j).trans (f ⟨j,hj⟩)⟩

private theorem carry :
    Horizon.check 224 (bits 16) 1506 signal 144 (Thirty.withTail 12 signal)=true := by
  decide +kernel

theorem transfer (r : Ready x n) :
    Distance x (n+224) 12 ∧ Ready (steps x 144) (n+224) := by
  have g : Horizon.Seen x (n+224) (144+1506) (Thirty.pulse 12 + 4^144*signal) :=
    Horizon.checked (m:=1506) (t:=144) (u:=signal) (b:=Thirty.withTail 12 signal) (by decide) (windows r).1 r.seen carry
  obtain ⟨p,q⟩ := Horizon.separate g (Thirty.fits 12)
  have a := (Thirty.seen x (n+224) 12).mp p
  refine ⟨a,q,a.stock ?_ wind⟩
  rw [Rec.split,r.field]
  funext i
  change stock (224+i)=stock i
  simp [stock,Stage.periodic,Nat.add_mod]

theorem turn (r : Ready x n) : Ready (steps x 144) (n+224) := (transfer r).2

/-- Check one raw bit at an arbitrary time. A lost input boundary drops
one or two leading rays at each step. A sample on a discarded ray fails. -/
def probe (w a m u : Nat) : Nat → Nat → Bool → Bool
  | 0, j, b => decide (j<w) && (a.testBit j == b)
  | t+1, j, b =>
    decide (2≤w) &&
    match m with
    | 0 =>
      let d := trim a
      decide (d≤j) && probe (w-d) (nex a 0 >>> d) 0 0 t (j-d) b
    | k+1 => probe w (masked w a (u%4)) k (u >>> 2) t j b

theorem probe_ok {w a m u t j : Nat} {b : Bool} (f : Window x n w a.testBit)
    (h : Horizon.Seen x n m u) (p : probe w a m u t j b=true) : steps x t (n+j)=b := by
  induction t generalizing x n w a m u j with
  | zero =>
    rw [probe,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at p
    exact (f j p.1).trans p.2
  | succ t ih =>
    rw [show t+1=1+t by omega,steps_add]
    cases m with
    | zero =>
      simp only [probe,Bool.and_eq_true,decide_eq_true_eq] at p
      rw [show n+j=n+trim a+(j-trim a) by omega]
      exact ih (Horizon.tail f p.1) (by trivial : Horizon.Seen (push x) _ 0 0) p.2.2
    | succ m =>
      simp only [probe,Bool.and_eq_true,decide_eq_true_eq] at p
      rw [Horizon.Seen] at h
      have g := Horizon.forward f p.1
      rw [h.1] at g
      exact ih g h.2 p.2

end Field.Pair.Prime.Rotor
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
