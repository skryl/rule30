import Rule30.BobbinLogicTailPrimeEpochSwitchPatch

/-! A triangular loader. Set each future selector and data cell once
on the initial row. The loader runs against a reference prefix only
and has no argument for the live alternative. -/

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed.Flight

set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false

def setRay (w : Tape) (j t : Nat) (b : Bool) :=
  cut w j (fun _ => w j ^^ data false w t j ^^ b)

theorem tuned (w : Tape) (j t : Nat) (b : Bool) :
    data false (setRay w j t b) t j = b := by
  let m := w j ^^ data false w t j ^^ b
  have h := toggle_same (cut_prefix w j (fun _ => m)) 0 t
  change (visit false (setRay w j t b) 0 j ^^ data false (setRay w j t b) t j) =
    (visit false w 0 j ^^ data false w t j) at h
  rw [Switch.start,Switch.start] at h
  have e : setRay w j t b j = (w j ^^ data false w t j ^^ b) := if_neg (by omega)
  rw [e] at h
  exact (show ∀x y z : Bool, (x ^^ y ^^ z)=x → z=y by decide) _ _ _ h

/-- Install the two bits of one instruction, in order of increasing
ray, then leave later cells available for subsequent instructions. -/
def pair (w : Tape) (j t : Nat) (x y : Bool) :=
  setRay (setRay w (j+1) t x) (j+2) t (y ^^ x)

theorem before (w : Tape) (j t : Nat) (x y : Bool) :
    Same (j+1) (pair w j t x y) w := by
  intro k hk
  rw [pair,setRay,cut,if_pos (by omega),setRay,cut,if_pos hk]

theorem pairReady (w : Tape) (j t : Nat) (x y : Bool) :
    let v := data false (pair w j t x y) t
    v (j+1)=x ∧ v (j+2)=(y ^^ x) := by
  have h : Same (j+2) (pair w j t x y) (setRay w (j+1) t x) :=
    fun _ hi => if_pos hi
  have g := (retained false _ _ t _).mpr h
  exact ⟨(g (j+1) (by omega)).trans (tuned _ _ _ _),tuned _ _ _ _⟩

def code (a : Tape) (r s : Nat) (x y : Nat → Bool) : Nat → Tape
  | 0 => cut a (r+1) empty
  | i+1 => pair (code a r s x y i) (r+2*i) (s+i) (x i) (y i)

variable {r s : Nat} {x y a : Tape}

theorem prefixKept (n : Nat) : Same (r+1) (code a r s x y n) a := by
  induction n with
  | zero => exact cut_prefix _ _ _
  | succ i ih =>
    intro j h
    exact (before _ (r+2*i) _ _ _ j (by omega)).trans (ih _ h)

theorem prepared (n i : Nat) (hi : i<n) :
    let v := data false (code a r s x y n) (s+i)
    v (r+2*i+1)=x i ∧ v (r+2*i+2)=(y i ^^ x i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i=n
    · subst i
      exact pairReady _ _ _ _ _
    have p : Same (r+2*n+1) (code a r s x y (n+1)) (code a r s x y n) :=
      before _ _ _ _ _
    have g := (retained false _ _ (s+i) _).mpr p
    dsimp only
    rw [g (r+2*i+1) (by omega),g (r+2*i+2) (by omega)]
    exact ih (by omega)

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed.Flight
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
