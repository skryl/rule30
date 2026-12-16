import Rule30.CopperGuardOctave

/-! Seven-bit preimage masks for every eastern continuation.
The second sample reads a genuine nonconstant Boolean function
of the remaining six bits. -/
namespace Rule30.Copper.GuardOctave
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick (wall clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option Elab.async false


def late (v : Nat) :=
  !v.testBit 1 && !v.testBit 2 && v.testBit 3 &&
    Quick.nand (v.testBit 4) (v.testBit 5 || v.testBit 6)

def plate (x : Row) := word x 1 7
def delay (x : Row) := late (plate x)
def Armed (x : Row) := Cap x 0 ∧ Quick.Ready (plate x)
def SetAt (x : Row) (s : Nat) := s.testBit (plate x)=true

def low : Nat := 0x55555555555555555555555555555555
def high : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def pending : Nat := 0x100000001000000010001000100
def safe := low ^^^ pending
def ready : Nat := 0x89898989898989898989898989898989
def all : Nat := 0xffffffffffffffffffffffffffffffff

def pull : Nat → Nat → Nat → Nat
  | _,0,s => s
  | p,d+1,s => pre 7 (clock p) (pull (p+1) d s)

def Moves (s p d r : Nat) := s &&& pull p d r=s
instance (s p d r : Nat) : Decidable (Moves s p d r) := by unfold Moves;infer_instance

variable {x : Row} {s p d r t : Nat}

private theorem book : ∀w : Fin 128,
    (low.testBit w.val=true ↔ w.val.testBit 0=false) ∧
    high.testBit w.val=w.val.testBit 0 ∧
    (pending.testBit w.val=true ↔ w.val.testBit 0=false ∧ late w.val=true) ∧
    (safe.testBit w.val=true ↔ w.val.testBit 0=false ∧ late w.val=false) ∧
    (ready.testBit w.val=true ↔ Quick.Ready w.val) ∧
    all.testBit w.val=true := by decide +kernel

theorem masks (x : Row) :
    (SetAt x low ↔ x 1=false) ∧ (SetAt x high ↔ x 1=true) ∧
    (SetAt x pending ↔ x 1=false ∧ delay x=true) ∧
    (SetAt x safe ↔ x 1=false ∧ delay x=false) ∧
    (SetAt x ready ↔ Quick.Ready (plate x)) ∧ SetAt x all := by
  obtain ⟨l,h,p,s,r,a⟩ := book ⟨plate x,short ..⟩
  have u : (plate x).testBit 0=x 1 := by
    rw [plate,word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero]
  dsimp only at l h p s r a
  rw [u] at l h p s
  exact ⟨l,by rw [SetAt,h],p,s,r,a⟩

theorem transfer (h : Stable x p d) (e : SetAt x (pull p d s)) :
    SetAt (run x d) s := by
  induction d generalizing p x with
  | zero => exact e
  | succ d ih =>
    have g : Stable (step x) (p+1) d := by
      intro t l
      rw [show p+1+t=p+(t+1) by omega,
        show run (step x) t=run x (t+1) by rw [Nat.add_comm t 1,run_add];rfl]
      exact h _ (by omega)
    have m : SetAt (step x) (pull (p+1) d s) := by
      rw [SetAt,pull,plate,←(show Cap x p from h 0 (by omega)).center] at e
      exact pre_step x 0 7 _ e
    rw [Nat.add_comm d 1,run_add]
    exact ih g m

theorem Moves.apply (u : Moves s p d r) (h : Stable x p d) (e : SetAt x s) :
    SetAt (run x d) r := by
  apply transfer h
  have b := congrArg (fun z : Nat => z.testBit (plate x)) u
  rw [SetAt] at e
  dsimp only at b
  rwa [Nat.testBit_and,e,Bool.true_and] at b

private theorem finite :
    Moves pending 7 8 high ∧ Moves safe 7 8 low ∧ Moves safe 7 9 ready ∧
    Moves ready 0 7 low ∧ Moves ready 0 8 ready := by decide +kernel

theorem pendingHigh : Moves pending 7 8 high := finite.1
theorem safeLow : Moves safe 7 8 low := finite.2.1
theorem safeReady : Moves safe 7 9 ready := finite.2.2.1
theorem readyLow : Moves ready 0 7 low := finite.2.2.2.1
theorem readyReady : Moves ready 0 8 ready := finite.2.2.2.2

end Rule30.Copper.GuardOctave
