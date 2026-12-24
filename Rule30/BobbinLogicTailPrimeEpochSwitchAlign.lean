import Rule30.BobbinLogicTailPrimeEpochSwitchReadout

/-!
Fix the origin of the accumulator. One of the first eight phases
is just after the enabling state with logical low bit zero. Its
first four visits cover the four control states at count zero.
Later loads move a whole number of laps from this common origin.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch
open Readout

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

variable {s : Tape} {R : Nat → Nat} {i d : Nat} {u : Nat → Bool} {p : Chain.Signs}

/-- A time shift will later be installed as an initial finite load. -/
def shift (s : Tape) (i k : Nat) := program s (2^i*k)

theorem shifts (s : Tape) (i k t : Nat) :
    shift (shift s i k) i t=shift s i (k+t) := by
  unfold shift program
  rw [←iterate,Nat.mul_add,Nat.mul_add]
  rw [Nat.add_comm (16*(2^i*t))]

theorem shifted_entry (s : Tape) (i k t : Nat) :
    entry (shift s i k) i t=entry s i (k+t) := by
  rw [entry,entry,atGate,atGate,shift,program_stage,Nat.mul_add,Nat.add_assoc]

theorem shifted_wires (s : Tape) (R : Nat → Nat) (i k t : Nat) :
    wires (shift s i k) R i t=wires s R i (k+t) := by
  funext j
  rw [wires,wires,samples,samples,shifted_entry]

def edgeBound (d i k : Nat) := d+24576*(16*(2^i*k))

theorem shifted_edge (e : Edge s d) (i k : Nat) :
    Edge (shift s i k) (edgeBound d i k) := growing e false _

theorem Tower.shift (h : Tower s d R) (i k : Nat) :
    Tower (Switch.shift s i k) (edgeBound d i k) R := by
  refine ⟨h.reset _,h.low,h.high,h.grows,fun j => ?_,fun j => (h.level j).shifted _⟩
  have z := h.bound j
  unfold edgeBound
  omega

theorem shift_device (h : Tower s d R) (a : Device s R i u p) (k : Nat) :
    Device (shift s i k) R i u p := by
  refine ⟨h.reset _,fun t => ?_⟩
  obtain ⟨b,c,e,f⟩ := a.2 (k+t)
  dsimp only
  rw [shifted_entry,shifted_entry,←Nat.add_assoc]
  refine ⟨?_,c,e,f⟩
  intro j l
  have v := b j l
  simpa only [shift,Chain.changed,Chain.view,bank,program_stage,Nat.mul_add,Nat.add_assoc]
    using v

namespace Readout

def after (p : Chain.Signs) := count p.a (!p.l,!p.r)
def blankPair (p : Chain.Signs) : Tape
  | 0 => (after p).1
  | 1 => (after p).2
  | _+2 => p.z && (after p).1

def base (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) :=
  Transit.Post.decode (wires s R i) (blankPair p) 3

def reference (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) :=
  shift s i (base s R i p)

theorem base_lt (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) :
    base s R i p<8 := Ruler.Tapped.Flow.small _ _ _

private theorem quiet (p : Chain.Signs) :
    hit p (after p)=false ∧ hit p (count p.a (after p))=false ∧
    hit p (count p.a (count p.a (after p)))=false := by
  rcases p with ⟨a,l,r,z⟩
  decide +revert +kernel

private theorem quiet_count (a : Device s R i u p)
    (first : pairAt s R i 0=after p) (lowZero : low s R i p 0=false) :
    ∀r<4,total s R i p r=0 := by
  obtain ⟨b,c,e⟩ := quiet p
  have z : total s R i p 0=0 := by rw [total,lowZero];rfl
  have l : total s R i p 1=0 := by rw [total,z,first,b];rfl
  have m : total s R i p 2=0 := by rw [total,l,next_pair a 0,first,c];rfl
  have n : total s R i p 3=0 := by rw [total,m,next_pair a 1,next_pair a 0,first,e];rfl
  intro r v
  rcases (by omega : r=0 ∨ r=1 ∨ r=2 ∨ r=3) with rfl|rfl|rfl|rfl
  · exact z
  · exact l
  · exact m
  exact n

theorem aligned (h : Tower s d R) (a : Device s R i u p) :
    ∀r<4,total (reference s R i p) R i p r=0 := by
  have e := Transit.Post.decode.reads (wire_digits h i) (blankPair p) 3
  have b : Arithmetic.Agree 3 (wires (reference s R i p) R i 0) (blankPair p) := by
    rw [reference,shifted_wires,Nat.add_zero]
    exact e
  refine quiet_count (shift_device h a _) (Prod.ext (b 0 (by decide)) (b 1 (by decide))) ?_
  have z : entry (reference s R i p) i 0 (R (i+2))=(p.z && (after p).1) := b 2 (by decide)
  have x : entry (reference s R i p) i 0 (R i)=(after p).1 := b 0 (by decide)
  rw [low,x,z,Bool.xor_self]

def pins (x : Pair) : Tape := fun j => if j=0 then x.1 else x.2

def position (s : Tape) (R : Nat → Nat) (i : Nat) (x : Pair) :=
  Transit.Post.decode (wires s R i) (pins x) 2

theorem position_lt (s : Tape) (R : Nat → Nat) (i : Nat) (x : Pair) :
    position s R i x<4 := Ruler.Tapped.Flow.small _ _ _

theorem position_ok (h : Tower s d R) (i : Nat) (x : Pair) :
    pairAt s R i (position s R i x)=x := by
  have b := Transit.Post.decode.reads (wire_digits h i) (pins x) 2
  exact Prod.ext (b 0 (by decide)) (b 1 (by decide))

theorem lap_pair (h : Tower s d R) (i k n : Nat) :
    pairAt s R i (k+4*n)=pairAt s R i k := by
  have e := h.words i
  exact Prod.ext (e.fixed (by decide : 0<2) k n) (e.fixed (by decide : 1<2) k n)

end Readout
end Field.Pair.Prime.Epoch.Half.Memory.Switch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
