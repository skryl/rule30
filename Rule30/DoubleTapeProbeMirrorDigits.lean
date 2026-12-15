import Rule30.DoubleTapeProbeMirrorRun

/-! The mixed register has a physical binary readout. Its lowest
three bits are the original octet. The decision for a third pass
is exactly the next bit at each depth. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror
open Ruler
set_option Elab.async false

def read (z : Memory) : Nat → Nat
  | 0 => low z
  | k+1 => read z k+radix k*(extra z k).toNat

variable {z : Memory}

theorem Valid.base (h : Valid z) : value z 0=low z := by
  have g := h.small
  rw [value,wait,show radix 0=8 by rfl]
  cases pin z <;> simp [reflect] <;> first | omega | split <;> omega

theorem Valid.digit (h : Valid z) (k : Nat) :
    value z (k+1)=value z k+radix k*(extra z k).toNat := by
  have l := wait.lt z k
  have t := h.immediate k
  rw [value,value,wait.next,(h.probe k).2,want,radix.double]
  cases pin z <;> cases high z k <;> cases e : test z k <;>
    rw [e] at t <;> simp [reflect] at t ⊢ <;> repeat first | omega | split

theorem Valid.read (h : Valid z) (k : Nat) : Mirror.read z k=value z k := by
  induction k with
  | zero => exact h.base.symm
  | succ k ih => rw [Mirror.read,ih,h.digit]

theorem Valid.low (h : Valid z) (k : Nat) : Mirror.low z=value z k%8 := by
  induction k with
  | zero => rw [h.base,Nat.mod_eq_of_lt h.small]
  | succ k ih =>
    rw [h.digit,radix,Nat.mul_assoc,Nat.add_mul_mod_self_left]
    exact ih

/-- Changing direction preserves the actual octet, despite the
potentially long trip to the two zero events. -/
theorem Valid.sameLow (h : Valid z) (k : Nat) (b : Bool) :
    Mirror.low (Mirror.turn z k b)=Mirror.low z := by
  have g := h.turn k b
  rw [g.1.low k,g.2.2,←h.low k]

/-- The final arithmetic pulse receives the original low digit and
the requested sign. Its two low output bits already appear three
ticks after this last pin reading. -/
theorem Valid.pulse (h : Valid z) (k : Nat) (b : Bool) :
    let u := Mirror.turn z k b
    let y := Mirror.step z k b
    pin u=b ∧ Mirror.low u=Mirror.low z ∧
    Mirror.low y=(Mirror.low z+(if b then 1 else 7))%8 ∧
    (view (frame u.cells 3) 0).value=Mirror.low y%4 := by
  have g := h.turn k b
  have e := h.sameLow k b
  have f := g.1.measure 1
  rw [g.2.1,e,Nat.one_mul] at f
  obtain ⟨d,w⟩ := g.1.ready
  have l : Mirror.low (Mirror.turn z k b)=d.val := w.measure.1
  have r : (Octet.move (pin (Mirror.turn z k b)) d).val=Mirror.low (Mirror.step z k b) := by
    rw [g.2.1,Mirror.step,f,←e,l]
    rfl
  exact ⟨g.2.1,e,f,w.measure.2.1.trans (by rw [r])⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror
