import Rule30.LampStopMeterDispatchPatch

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

/-!
The independent selectors generate two NAND cells. Force the first
low to release an otherwise dormant switch. Force the second high on
an active switch to change both the emitted bit and its timing.
The alternate plates in this proof only witness equality to the
single-cell diagnostic on the entire changed row.
-/

namespace Field.Machine.Finite.Beacon.Dispatch
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def forced (a b : Bool) : Nat :=
  if b then
    if a then tile true true else 0xf8a3e28f8a3e28934b26ea3e2ea3e28f8a3e28
  else
    if a then 0xf8a3e2ea3e33fefe430b8ba8f8a3e28f8a3e28
    else 0xf8a3e2ea3e33fefe430b8a3e2ea3e28f8a3e28

def diverted : Nat := 0xf8a24d2fb28931f389e2eba8f8a3e28f8a3e28

theorem press (a b : Bool) : Patch.One (tile a b) (forced a b) 8 74 false := by
  constructor
  · decide
  · unfold Patch.Guard
    cases a <;> cases b <;> decide +kernel
  · cases a <;> cases b <;> decide +kernel

theorem redirect : Patch.One (tile true true) diverted 12 81 true := by
  constructor
  · decide
  · unfold Patch.Guard
    decide +kernel
  · decide +kernel

theorem enabled (a b : Bool) : Emits (forced a b) 4 true := by
  intro x n w
  have s : Future x (n+2+(150+2)) ((stack 4).reverse++register true) := by
    apply free_ok (Range.inside (l:=150) w)
    cases a <;> cases b <;> decide +kernel
  obtain ⟨h,g⟩ := Live.split s
  exact ⟨h,⟨g⟩⟩

theorem delayed : Emits diverted 5 false := by
  intro x n w
  have s : Future x (n+2+(150+2)) ((stack 5).reverse++register false) := by
    apply free_ok (Range.inside (l:=150) w)
    decide +kernel
  obtain ⟨h,g⟩ := Live.split s
  exact ⟨h,⟨g⟩⟩

def latch (L k : Nat) := site (edge L (k+1)) 8 74
def returnPin (L k : Nat) := site (edge L (k+1)) 12 81

theorem generated {L : Nat} (f : Program L) (p q : Bits) (k : Nat) :
    Rule30.run (board f p q) 8 (latch L k)=(!(p k && q k)) ∧
    Rule30.run (board f p q) 12 (returnPin L k)=(!(p k && q k)) := by
  have h := Patch.matchAt f (labels p q) k
  have z : ∀a b : Bool, (Patch.image (tile a b) 8).testBit 74=(!(a && b)) ∧
      (Patch.image (tile a b) 12).testBit 81=(!(a && b)) := by decide +kernel
  exact ⟨(Patch.inside h 8 74 (by decide) (by decide)).trans (z _ _).1,
    (Patch.inside h 12 81 (by decide) (by decide)).trans (z _ _).2⟩

end Field.Machine.Finite.Beacon.Dispatch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
