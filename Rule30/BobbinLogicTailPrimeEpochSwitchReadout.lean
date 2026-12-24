import Rule30.BobbinLogicTailPrimeEpochSwitchDrive
import Rule30.TransitPostCode

/-!
A fixed register code for the accumulated number of signed tests.
The least bit is the raw target with a possible correction by the
first control. Higher bits use a reversible change of coordinates.
The count is unbounded but the enabling condition has period four.
The code is for one reference orbit and is external to the cells.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Readout
open Arithmetic (Transform Unitriangular)
open Ruler.Tapped.Flow (Digital)
open Transit.Post (convert)

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def hit (p : Chain.Signs) (x : Pair) := (x.1 ^^ p.l) && (x.2 ^^ p.r)

def pairAt (s : Tape) (R : Nat → Nat) (i k : Nat) := counter (entry s i k) R i
def wires (s : Tape) (R : Nat → Nat) (i : Nat) : Ruler.Tapped.Flow.Bits := fun k j => samples s R i j k

def low (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (k : Nat) :=
  entry s i k (R (i+2)) ^^ (p.z && entry s i k (R i))

def total (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) : Nat → Nat
  | 0 => (low s R i p 0).toNat
  | k+1 => total s R i p k + (hit p (pairAt s R i k)).toNat

def value (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (k : Nat) : Tape
  | 0 => (pairAt s R i k).1
  | 1 => (pairAt s R i k).2
  | j+2 => (total s R i p k).testBit j

variable {s : Tape} {R : Nat → Nat} {i d : Nat} {u : Nat → Bool} {p : Chain.Signs}

theorem next_pair (h : Device s R i u p) (k : Nat) :
    pairAt s R i (k+1)=count p.a (pairAt s R i k) := (h.2 k).2.2.1

private theorem once (p : Chain.Signs) (x : Pair) :
    let f := count p.a
    (hit p x).toNat + (hit p (f x)).toNat + (hit p (f (f x))).toNat +
      (hit p (f (f (f x)))).toNat = 1 := by
  rcases p with ⟨a,l,r,z⟩
  rcases x with ⟨b,c⟩
  decide +revert +kernel

theorem four (h : Device s R i u p) (k : Nat) :
    total s R i p (k+4)=total s R i p k+1 := by
  rw [total,total,total,total,next_pair h (k+2),next_pair h (k+1),next_pair h k]
  have a := once p (pairAt s R i k)
  dsimp only at a
  omega

theorem blocks (h : Device s R i u p) (k j : Nat) :
    total s R i p (k+4*j)=total s R i p k+j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ,←Nat.add_assoc,four h,ih,Nat.add_assoc]

theorem quotient (h : Device s R i u p) (k : Nat) :
    total s R i p k=total s R i p (k%4)+k/4 := by
  have a := blocks h (k%4) (k/4)
  rwa [Nat.mod_add_div] at a

theorem unbounded (h : Device s R i u p) (n : Nat) : ∃k,n<total s R i p k := by
  refine ⟨0+4*(n+1),?_⟩
  rw [blocks h]
  omega

private theorem parity (n : Nat) (b : Bool) :
    (n+b.toNat).testBit 0=(n.testBit 0 ^^ b) := by
  cases b
  · simp
  rw [Nat.add_comm,Bool.xor_true]
  exact Nat.testBit_two_pow_add_eq n 0

/-- The parity of the count uses at most two raw cells. -/
theorem first_bit (h : Device s R i u p) (k : Nat) :
    (total s R i p k).testBit 0=low s R i p k := by
  induction k with
  | zero =>
    rw [total]
    exact (show ∀b : Bool,b.toNat.testBit 0=b by decide) _
  | succ k ih =>
    have a : entry s i (k+1) (R i)=(!entry s i k (R i)) :=
      congrArg Prod.fst (next_pair h k)
    have b : entry s i (k+1) (R (i+2))=
        (entry s i k (R (i+2)) ^^ (p.z ^^ hit p (pairAt s R i k))) := (h.2 k).2.2.2
    rw [total,parity,ih,low,low,a,b]
    exact (show ∀x y z t : Bool,
      (y ^^ (z && x) ^^ t)=(y ^^ (z ^^ t) ^^ (z && !x)) by decide) _ _ _ _

theorem wire_digits (h : Tower s d R) (i : Nat) : Digital (wires s R i) := by
  intro j k
  exact (show ∀a b : Bool,a≠b → a=(!b) by decide) _ _ (h.words i j k)

theorem value_digits (h : Tower s d R) (a : Device s R i u p) :
    Digital (value s R i p) := by
  intro j k
  match j with
  | 0 => exact wire_digits h i 0 k
  | 1 => exact wire_digits h i 1 k
  | j+2 =>
    rw [value,value,Nat.pow_add,Nat.mul_comm (2^j),blocks a,Nat.add_comm,
      Nat.testBit_two_pow_add_eq]

def Code (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) :=
  ∃decode encode : Transform,
    Unitriangular decode ∧ Unitriangular encode ∧
    (∀w,encode (decode w)=w) ∧ (∀w,decode (encode w)=w) ∧
    (∀k,decode (wires s R i k)=value s R i p k) ∧
    (∀k,(total s R i p k).testBit 0=low s R i p k) ∧
    (∀n,∃k,n<total s R i p k)

/-- Neither map takes the time as input. Each recovered bit uses
    just its own finite prefix. Constructing those maps can require
    the reference orbit through exponentially many visits. -/
theorem code (h : Tower s d R) (a : Device s R i u p) : Code s R i p := by
  have x := wire_digits h i
  have y := value_digits h a
  exact ⟨convert _ _,convert _ _,convert.unit x y,convert.unit y x,
    convert.undo x y,convert.undo y x,convert.spec x y,first_bit a,unbounded a⟩

theorem all_ranks :
    ∃d R g,Tower (input false empty) d R ∧ Connected (input false empty) R g ∧
      ∀i,Code (input false empty) R i (g i) := by
  obtain ⟨d,R,g,h,c⟩ := connected
  exact ⟨d,R,g,h,c,fun i => code h (c i).1⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Readout
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
