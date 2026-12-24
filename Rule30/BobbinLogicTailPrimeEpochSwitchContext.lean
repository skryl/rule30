import Rule30.BobbinLogicTailPrimeEpochSwitchHigh

/-!
Install any finite input, then use one fixed sampling schedule for
every choice of controls and targets. The signed gate only requires
one common setting of the other lower logical digits. Every setting
of the two controls, the physical target and any finite higher word
occurs along each execution. No cell is changed between samples.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register
open Readout
open Arithmetic (Agree)
open Transit

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

variable {s : Tape} {R : Nat → Nat} {d i : Nat} {p : Chain.Signs} {f : Nat → Bool}

/-- First visit just after increment. It depends only on the initial
    controller and the fixed reference, never on the accumulator. -/
def delayToCarry (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (x : Pair) :=
  4-position (reference s R i p) R i x

theorem bounded (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (x : Pair) :
    0<delayToCarry s R i p x ∧ delayToCarry s R i p x≤4 := by
  have l := position_lt (reference s R i p) R i x
  unfold delayToCarry
  omega

/-- The first component is the current simulated natural. The second
    is the raw cell at the selected rank, from that same visit. -/
def observed (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs)
    (v : Model) (m k : Nat) : Nat × Bool :=
  let t := 4*k+delayToCarry s R i p v.1
  ((runModel p v t).2, entry (install s R i p v) i t (R (i+(m+2))))

theorem observed_eq (h : Tower s d R) (a : Device s R i f p) (v : Model) (m k : Nat) :
    observed s R i p v m k=(v.2+1+k,physical s R i p (v.2+1+k) m) := by
  obtain ⟨x,n⟩ := v
  let j := position (reference s R i p) R i x
  have l : j<4 := position_lt ..
  have w : j+delayToCarry s R i p x=4 := by unfold delayToCarry;omega
  dsimp only [observed,physical]
  rw [progress h a,launch,
    show n+(j+(4*k+delayToCarry s R i p x))/4=n+1+k by omega,
    show j+4*n+(4*k+delayToCarry s R i p x)=4*(n+1+k) by omega]

/-- The same gate works for all inputs, counts and old raw values.
    The two chosen lower bits are free. Other lower bits must agree
    with the fixed context. -/
def Addresses (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) :=
  ∀a b m : Nat,a<b → b<m → ∃aux l r z,∀v k,
    let old := observed s R i p v m k
    let next := observed s R i p v m (k+1)
    let x := old.1.testBit a
    let y := old.1.testBit b
    Agree m (logical old.1) (Lag.branch aux a b x y) →
      next.2=(old.2 ^^ (z ^^ ((x ^^ l) && (y ^^ r))))

theorem addresses (h : Tower s d R) (a : Device s R i f p) : Addresses s R i p := by
  intro x y m lt hi
  obtain ⟨aux,l,r,z,gate⟩ := high_gate h i p lt hi
  refine ⟨aux,l,r,z,fun v k => ?_⟩
  dsimp only
  rw [observed_eq h a,observed_eq h a,←Nat.add_assoc]
  exact gate _ _ _

/-- No input excludes any gate case. At a fixed input, each prescribed
    finite higher word, old target and lower word appear once per
    period of length 2^width or more frequently. -/
def Occurs (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) :=
  ∀v m width,m<width → ∀low high : Tape,∀old : Bool,∃k<2^width,∀j,
    let now := observed s R i p v m (k+2^width*j)
    Agree m (logical now.1) low ∧ now.2=old ∧
      ∀t,m<t → t<width → now.1.testBit t=high t

theorem occurs (h : Tower s d R) (a : Device s R i f p) : Occurs s R i p := by
  intro v m width lt low high old
  obtain ⟨k,b,e⟩ := reaches h i p lt (v.2+1) low high old
  refine ⟨k,b,fun j => ?_⟩
  dsimp only
  rw [observed_eq h a]
  exact e j

/-- A single hierarchy supports all these operations on each of its
    compiled executions. Neither the choice of raw addresses
    nor the choice of a signed table introduces a new external input. -/
theorem addressed :
    ∃d R g,Tower (input false empty) d R ∧ Connected (input false empty) R g ∧
      ∀i,Uniform (input false empty) d R i (g i) ∧
        Branches (input false empty) R i (g i) (g (i+1)) ∧
        Addresses (input false empty) R i (g i) ∧
        Occurs (input false empty) R i (g i) := by
  obtain ⟨d,R,g,h,c,w⟩ := controlled
  exact ⟨d,R,g,h,c,fun i =>
    ⟨(w i).1,(w i).2,addresses h (c i).1,occurs h (c i).1⟩⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
