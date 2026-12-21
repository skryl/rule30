import Rule30.BobbinLogicTailPrimeEpochReleaseLevels

/-!
A Boolean observation about a target bordering a generated control
and an independent wire. Their OR has odd two-variable parity. Thus,
at exactly one of two consecutive observations, the target is a
signed AND of the control and wire, masked by its own literal.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Indexed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open SixPulse Command Release
open Rule30.Pulse.Five (Formula)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000


def nonlinear (f : Bool → Bool → Bool) :=
  f false false ^^ f false true ^^ f true false ^^ f true true

def signed (a b c u d : Bool) := c ^^ ((u ^^ a) && (d ^^ b))

theorem classify (f : Bool → Bool → Bool) (h : nonlinear f=true) :
    ∃a b c,∀u d, f u d=signed a b c u d := by
  let a := f false false ^^ f false true
  let b := f false false ^^ f true false
  refine ⟨a,b,f false false ^^ (a && b),?_⟩
  intro u d
  dsimp only [a,b,signed]
  unfold nonlinear at h
  cases u <;> cases d <;>
    generalize f false false=m at h ⊢ <;> generalize f false true=n at h ⊢ <;>
    generalize f true false=p at h ⊢ <;> generalize f true true=q at h ⊢ <;>
    revert h <;> revert m n p q <;> decide +kernel

def second (x v : Bool → Bool) (f : Bool → Bool → Bool) (u d : Bool) :=
  f u d ^^ ((d ^^ v u) || x u)

theorem switch (x v : Bool → Bool) (f : Bool → Bool → Bool) (h : x true≠x false) :
    nonlinear (second x v f)=(!nonlinear f) := by
  unfold nonlinear second
  generalize x false=a at h ⊢
  generalize x true=b at h ⊢
  generalize v false=c;generalize v true=d
  generalize f false false=e;generalize f false true=g
  generalize f true false=i;generalize f true true=j
  revert h; revert a b c d e g i j
  decide +kernel

theorem choose (x v : Bool → Bool) (f : Bool → Bool → Bool) (h : x true≠x false) :
    ∃e a b c : Bool,∀u d, (if e then second x v f u d else f u d)=signed a b c u d := by
  cases g : nonlinear f
  · have q := switch x v f h
    rw [g] at q
    exact ⟨true,classify (second x v f) q⟩
  exact ⟨false,classify f g⟩

end Field.Pair.Prime.Epoch.Half.Memory.Indexed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
