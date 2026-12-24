import Rule30.BobbinLogicTailPrimeEpochSwitchSensitive
import Rule30.BobbinLogicTailPrimeEpochSwitchSuffix

/-!
One fixed physical input pin controls repeated conditional writes
at arbitrarily distant targets. The baseline pair consists of two
finite patches differing at just the pin. At any witnessed target,
replace the entire suffix from the target onward by arbitrary common
data. This leaves the repeated hold/flip choice unchanged.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

variable {R : Nat → Nat} {s a b : Tape} {d i m t cap : Nat}

def choose (a b : Tape) (bit : Bool) := if bit then b else a

/-- The fixed mask and sign can depend on the target. The suffix
    starts at the target, so its first bit selects the old value
    while all following positions remain free. -/
def Controls (R : Nat → Nat) (i m : Nat) (a b : Tape) :=
  ∃q mask sign,∀bit tail j,
    let w := cut (choose a b bit) (site R i m) tail
    let t := q+period R i m*j
    let old := trace w R i 0 t m
    let new := trace w R i 0 (t+1) m
    old=(tail 0 ^^ mask) ∧ new=(old ^^ (bit ^^ sign))

private theorem free (R : Nat → Nat) (i m : Nat) (a : Tape)
    (e : a (site R i m)=false) (tail : Tape) (t : Nat) :
    trace (cut a (site R i m) tail) R i 0 t m=(tail 0 ^^ trace a R i 0 t m) := by
  let j := site R i m
  let w := cut a j tail
  have r : w j=tail 0 := cut_tail a j tail 0
  have q := toggle_same (cut_prefix a j tail) 0 (moment i 0 t)
  change (visit false w 0 j ^^ data false w (moment i 0 t) j)=
    (visit false a 0 j ^^ data false a (moment i 0 t) j) at q
  rw [Switch.start,Switch.start,r,e,Bool.false_xor] at q
  rw [direct,direct]
  exact (show ∀x y z : Bool,(x ^^ y)=z → y=(x ^^ z) by decide) _ _ _ q

theorem controls (start : a (site R i m)=false ∧ b (site R i m)=false)
    (e : request a R i m t≠request b R i m t) : Controls R i m a b := by
  obtain ⟨q,_,_,old,diff⟩ := equal_old e
  let x := trace a R i 0 q m
  let y := trace a R i 0 (q+1) m
  have set (bit : Bool) : choose a b bit (site R i m)=false := by
    cases bit
    · exact start.1
    exact start.2
  have before (bit : Bool) : trace (choose a b bit) R i 0 q m=x := by
    cases bit
    · rfl
    exact old.symm
  have after (bit : Bool) : trace (choose a b bit) R i 0 (q+1) m=(y ^^ bit) := by
    cases bit
    · exact (Bool.xor_false _).symm
    exact (show ∀x y : Bool,x≠y → y=(x ^^ true) by decide) _ _ diff
  refine ⟨q,x,x ^^ y,fun bit tail j => ?_⟩
  dsimp only
  rw [Nat.add_right_comm q _ 1,cycle,cycle,free _ _ _ _ (set bit),free _ _ _ _ (set bit),
    before,after]
  exact ⟨rfl,(show ∀a x y b : Bool,(a ^^ (y ^^ b))=((a ^^ x) ^^ (b ^^ (x ^^ y)))
    by decide) _ _ _ _⟩

theorem beyond (h : Tower s d R) (i m : Nat) : m<site R i m := by
  have l (j : Nat) : j≤R j := by
    induction j with
    | zero => omega
    | succ j ih => exact Nat.lt_of_le_of_lt ih (h.grows j)
  exact Nat.lt_of_lt_of_le (by omega : m<i+(m+2)) (l _)

/-- The two blank-ended installations themselves already realize
    the gate. They are obtained by taking the replacement suffix
    all false, strictly beyond both finite patches. -/
theorem remote (h : Tower s d R) (e : Edge s d) (i : Nat) (p : Chain.Signs) :
    ∃a b k cap,Literal a b k cap ∧ R (i+2)≤k ∧
      ∀bound,∃m,bound<m ∧ cap<site R i m ∧ Controls R i m a b := by
  obtain ⟨a,b,k,cap,l,q,w⟩ := sensitive h e i p
  refine ⟨a,b,k,cap,l,q,fun bound => ?_⟩
  obtain ⟨m,c,t,z⟩ := w (bound+cap)
  have r := beyond h i m
  exact ⟨m,by omega,by omega,controls (l.tail _ (by omega)) z⟩

theorem one_pin :
    ∃d R g,Tower West.seed d R ∧ Connected West.seed R g ∧
      ∀i,∃a b k cap,Literal a b k cap ∧ R (i+2)≤k ∧
        ∀bound,∃m,bound<m ∧ cap<site R i m ∧ Controls R i m a b := by
  obtain ⟨d,e⟩ := blank false
  obtain ⟨R,h⟩ := tower (installed false empty) e
  obtain ⟨g,c⟩ := h.connected e
  exact ⟨d,R,g,h,c,fun i => remote h e i (g i)⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
