import Rule30.BobbinLogicTailPrimeEpochCascadeMask
import Rule30.BobbinLogicTailPrimeEpochInfiniteGate

/-!
A two-command specification. The independent 2-bit address advances
on both commands. The first writes Y and preserves Z. The second
preserves the generated Y and writes Z using it and the new address.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Cascade
open Program.Stream
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

variable {i w j : Nat}

def number (a b : Bool) := a.toNat + 2*b.toNat
def read (i : Nat) (a b : Bool) := i.testBit (number a b)
def use (i : Nat) (a b y : Bool) := i.testBit (4+number a b+4*y.toNat)

def bits (a b y z : Bool) := number a b + 2^29*number y z

def init (w : Nat) (a b y z : Bool) := w ^^^ tiles 31 4096 (bits a b y z)

def install (w i : Nat) (a b : Bool) (s : Tape) : Tape := fun j =>
  if j=0 then a else if j=1 then b else if j<29 then take 31 i w j else s (j-29)

def Clean (w : Nat) := w &&& tiles 31 4096 ((2^29-1)-3)=w

def choose (a b : Bool) (y : Nat) :=
  let j := 4+number a b
  stripe j ^^^ (y &&& (stripe j ^^^ stripe (j+4)))

def Test (w : Nat) (a b y z : Bool) :=
  let x := batch 31 4096 clock.reverse (init w a b y z)
  let v := batch 31 4096 clock.reverse x
  strip x 29=(literal y ^^^ stripe (number a b)) ∧
  strip x 30=literal z ∧ strip v 29=strip x 29 ∧
  strip v 30=(literal z ^^^ choose (!a) (b ^^ a) (strip x 29))

def Certified (w : Nat) := Clean w ∧ ∀a b y z : Bool, Test w a b y z

private theorem bounded (a b y z : Bool) : bits a b y z < 2^31 := by
  decide +revert +kernel

private theorem marked (l : j<31) (a b y z : Bool) (q : Bool) :
    ((q && (((2^29-1)-3 : Nat).testBit j)) ^^ ((bits a b y z).testBit j)) =
    (if j=0 then a else if j=1 then b else if j<29 then q else if j=29 then y else z) := by
  have f : ∀ (j : Fin 31) (a b y z q : Bool),
      ((q && (((2^29-1)-3 : Nat).testBit j.val)) ^^ ((bits a b y z).testBit j.val)) =
      (if j.val=0 then a else if j.val=1 then b else if j.val<29 then q
       else if j.val=29 then y else z) := by decide +kernel
  exact f ⟨j,l⟩ a b y z q

theorem installed (h : i<4096) (c : Clean w) (a b : Bool) (s : Tape) :
    Same 31 (take 31 i (init w a b (s 0) (s 1))) (install w i a b s) := by
  intro j l
  have e := congrArg (fun n : Nat => n.testBit (31*i+j)) c
  dsimp only at e
  rw [Nat.testBit_and,tiled (by decide) h l] at e
  rw [take,init,Nat.testBit_xor,tiled (bounded _ _ _ _) h l,←e,marked l,install,take]
  by_cases p : j<29
  · simp [p]
  rcases (by omega : j=29 ∨ j=30) with rfl|rfl <;> rfl

theorem chosen (h : i<4096) (a b : Bool) (y : Nat) :
    (choose a b y).testBit (31*i)=use i a b (y.testBit (31*i)) := by
  have z : number a b<4 := by decide +revert +kernel
  simp only [choose,Nat.testBit_xor,Nat.testBit_and,index h (show 4+number a b<12 by omega),
    index h (show 4+number a b+4<12 by omega),use]
  cases y.testBit (31*i) <;> simp

end Field.Pair.Prime.Epoch.Half.Memory.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
