import Rule30.BobbinLogicTailPrimeEpochSwitchParity

/-!
A raw hold or flip selected by the parity of the accumulated natural.
Both parities and both old target values are independent, even with
all initial input bits above the first two held fixed. The reading
schedule is fixed by the two-bit starting controller.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register
open Readout

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

variable {s : Tape} {R : Nat → Nat} {i d : Nat} {u v : Nat → Bool}
variable {p q : Chain.Signs}

private theorem starting (h : Tower s d R) (a : Device s R i u p)
    (e : ∀r<4,Readout.total s R i p r=0) (x : Pair) (n t : Nat) :
    (runModel p (x,n) t).2=n+(position s R i x+t)/4 := by
  let b := position s R i x
  have f (k : Nat) :
      pairAt s R i (b+k)=(runModel p (x,n) k).1 ∧
      (runModel p (x,n) k).2=n+Readout.total s R i p (b+k) := by
    induction k with
    | zero =>
      rw [Nat.add_zero,e _ (position_lt ..),Nat.add_zero,runModel]
      exact ⟨position_ok h i x,rfl⟩
    | succ k ih =>
      rw [←Nat.add_assoc,next_pair a,Readout.total,ih.1,runModel,tick]
      dsimp only
      rw [ih.2,Nat.add_assoc]
      exact ⟨rfl,rfl⟩
  have z := (f t).2
  rw [quotient a,e _ (by omega),Nat.zero_add] at z
  exact z

theorem progress (h : Tower s d R) (a : Device s R i u p) (x : Pair) (n t : Nat) :
    (runModel p (x,n) t).2=n+(position (reference s R i p) R i x+t)/4 :=
  starting (h.shift _ _) (shift_device h a _) (Readout.aligned h a) _ _ _

theorem launch (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs)
    (x : Pair) (n t : Nat) :
    entry (install s R i p (x,n)) i t =
      entry s i (Readout.base s R i p+(position (reference s R i p) R i x+4*n+t)) := by
  dsimp only [install,loadTime]
  rw [shifted_entry,reference,shifted_entry]

/-- Adding two to the natural input reverses the old target at
    every visit. This change leaves the tested parity unchanged. -/
theorem opposite (h : Tower s d R) (i : Nat) (p : Chain.Signs) (x : Pair) (n t : Nat) :
    entry (install s R i p (x,n+2)) i t (R (i+3))≠
      entry (install s R i p (x,n)) i t (R (i+3)) := by
  rw [launch,launch]
  let q := position (reference s R i p) R i x
  rw [show Readout.base s R i p+(q+4*(n+2)+t)=Readout.base s R i p+(q+4*n+t)+2^3 by omega]
  exact h.words i 3 _

/-- The high part of the natural operand may be any number. -/
theorem independent (h : Tower s d R) (i : Nat) (p : Chain.Signs) (x : Pair)
    (t k high : Nat) (bit old : Bool) :
    ∃u<4,let n := 4*high+u
         (n+k+1).testBit 0=bit ∧ entry (install s R i p (x,n)) i t (R (i+3))=old := by
  have flip (n : Nat) : (n+1).testBit 0=(!n.testBit 0) := by
    rw [Nat.add_comm]
    exact Nat.testBit_two_pow_add_eq n 0
  obtain ⟨a,l,e⟩ : ∃a<2,(4*high+a+k+1).testBit 0=bit := by
    by_cases v : (4*high+0+k+1).testBit 0=bit
    · exact ⟨0,by decide,v⟩
    refine ⟨1,by decide,?_⟩
    rw [show 4*high+1+k+1=4*high+0+k+1+1 by omega,flip]
    exact (show ∀x y : Bool,x≠y → (!x)=y by decide) _ _ v
  by_cases y : entry (install s R i p (x,4*high+a)) i t (R (i+3))=old
  · exact ⟨a,by omega,e,y⟩
  refine ⟨a+2,by omega,?_,?_⟩
  · rw [show 4*high+(a+2)+k+1=4*high+a+k+1+1+1 by omega,flip,flip,Bool.not_not]
    exact e
  rw [←Nat.add_assoc]
  exact (show ∀x y z : Bool,x≠y → y≠z → x=z by decide) _ _ _
    (opposite h i p x (4*high+a) t) y

def Branches (s : Tape) (R : Nat → Nat) (i : Nat) (p q : Chain.Signs) :=
  ∃mask sign : Bool,∀x : Pair,∃d,0<d ∧ d<8 ∧ ∀n k,
    let w := install s R i p (x,n)
    let t := 4*k+d
    let value := (runModel p (x,n) t).2
    let a := entry w i t
    let b := entry w i (t+2)
    value=n+k+1 ∧
    a (R (i+1))=(!q.l) ∧ a (R (i+2))=(value.testBit 0 ^^ mask) ∧
    b (R (i+3))=(a (R (i+3)) ^^ (value.testBit 0 ^^ sign))

theorem decision (h : Tower s d R) (a : Device s R i u p)
    (b : Device s R (i+1) v q) : Branches s R i p q := by
  obtain ⟨r,l,mask,sign,e⟩ := parity_gate h a b
  refine ⟨mask,sign,fun x => ?_⟩
  let j := position (reference s R i p) R i x
  have m : j<4 := position_lt ..
  let wait := 4+r-j
  have w : j+wait=4+r := by unfold wait;omega
  refine ⟨wait,by omega,by omega,fun n k => ?_⟩
  have z : (runModel p (x,n) (4*k+wait)).2=n+k+1 := by
    rw [progress h a]
    change n+(j+(4*k+wait))/4=n+k+1
    omega
  have z₀ : Readout.base s R i p+(j+4*n+(4*k+wait))=Readout.base s R i p+r+4*(n+k+1) := by omega
  have z₁ : Readout.base s R i p+(j+4*n+(4*k+wait+2))=Readout.base s R i p+r+4*(n+k+1)+2 := by omega
  dsimp only
  rw [z,launch,launch,z₀,z₁]
  exact ⟨rfl,e (n+k+1)⟩

/-- The unbounded register and its physical parity test use exactly
    the same installation and initial data. The target is a higher
    site in this hierarchy, not an independent second counter. -/
theorem controlled :
    ∃d R g,Tower (input false empty) d R ∧ Connected (input false empty) R g ∧
      ∀i,Uniform (input false empty) d R i (g i) ∧
        Branches (input false empty) R i (g i) (g (i+1)) := by
  obtain ⟨d,R,g,h,c,w⟩ := accumulators
  exact ⟨d,R,g,h,c,fun i => ⟨w i,decision h (c i).1 (c (i+1)).1⟩⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
