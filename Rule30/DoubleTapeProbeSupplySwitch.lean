import Rule30.DoubleTapeProbeSupplyTrial

/-! The instruction inside the transfer is one actual Rule 30
neighborhood. At this tick both inputs can be read locally. One
is the receiver itself and the other is the OR of its two neighbors.
The polarity of each reading is fixed for all trials at this depth. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Supply
open Ruler
set_option Elab.async false

def sense (x : Row) (p : Nat) (r : Nat → Int) (k : Nat) :=
  gate (frame (openRow x p r k false) (contact x p r k)) (r (k+1))

def code (x : Row) (p : Nat) (r : Nat → Int) (k : Nat) :=
  frame (openRow x p r k true) (contact x p r k) (r (k+1)) ^^ prior x p r k

variable {x : Row} {p : Nat} {r : Nat → Int}

theorem Driver.command (h : Driver x p r) (k : Nat) (b d : Bool) (m : Nat) :
    let j := r (k+1)
    let u := Supply.contact x p r k
    let z := trial x p r k b d m
    gate (frame z u) j=(b ^^ sense x p r k) ∧
    frame z u j=(d ^^ code x p r k) ∧
    frame z (u+1) j=(d ^^ code x p r k ^^ (b ^^ sense x p r k)) := by
  have c := h.contact k
  dsimp only
  have t := h.trace k b d m (Supply.contact x p r k)
  have a : gate (frame (trial x p r k b d m) (Supply.contact x p r k)) (r (k+1))=
      (b ^^ sense x p r k) := by
    rw [gate,t.1 _ (by omega),t.1 _ (by omega)]
    cases b
    · rw [Bool.false_xor];rfl
    exact (show ∀ u v : Bool, u≠v → u=(true ^^ v) by decide) _ _ c.active
  have e : frame (trial x p r k b d m) (Supply.contact x p r k) (r (k+1))=
      (d ^^ code x p r k) := by
    rw [t.2,code]
    have eq : frame (openRow x p r k b) (Supply.contact x p r k) (r (k+1))=
        frame (openRow x p r k true) (Supply.contact x p r k) (r (k+1)) := by
      cases b
      · exact c.same.symm
      rfl
    rw [eq]
    exact (show ∀ q w v : Bool, (q ^^ (w ^^ v))=(w ^^ (q ^^ v)) by decide) _ _ _
  exact ⟨a,e,by rw [update,a,e]⟩

theorem Driver.passive (h : Driver x p r) (k : Nat) (d : Bool) (m : Nat) :
    let b := sense x p r k
    let u := Supply.contact x p r k
    let z := trial x p r k b d m
    let y := trial x p r k (!b) d m
    Contact z y (r (k+1)) (time p k) u ∧ gate (frame z u) (r (k+1))=false := by
  dsimp only
  refine ⟨?_,by rw [(h.command ..).1,Bool.xor_self]⟩
  cases sense x p r k
  · exact (h.trialContact ..).symm
  exact h.trialContact ..

/-- At the selected instruction a one-cell change on the inactive
branch writes the active branch's result on the next tick. -/
theorem Driver.pin (h : Driver x p r) (k : Nat) (d : Bool) (m : Nat) :
    let b := sense x p r k
    let j := r (k+1)
    let u := Supply.contact x p r k
    let z := trial x p r k b d m
    let y := trial x p r k (!b) d m
    ∃ i, (i=j+1 ∨ i=j+2) ∧ frame z u i=false ∧ frame y u i=true ∧
      frame (flip (frame z u) i) 1 j=frame y (u+1) j ∧
      frame z (u+1) j=frame z u j ∧ frame y (u+1) j= !frame z u j := by
  have q := h.passive k d m
  exact q.1.pin q.2

/-- Editing the written cell in the high transfer changes the
input that actually reaches the next transfer. It changes this
input throughout all subsequent evolution along its ray. -/
theorem Driver.switch (h : Driver x p r) (k s : Nat) :
    let j := r (k+1)
    let u := Supply.contact x p r k
    let t := time p k
    let z := Supply.visit x p k
    let w := frame (flip (frame z (u+1)) j) (t-(u+1))
    w j=false ∧ Rightmost (frame w s) (frame (Supply.visit x p (k+1)) s) j := by
  have c := h.contact k
  have r := c.retain _ c.before (Nat.le_refl _)
  rw [(h.transfer k false).2.2.2,(h.high k).2] at r
  exact ⟨r.2,Ruler.front r.1 s⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Supply
