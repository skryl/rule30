import Rule30.MarchChoicePhysical
import Rule30.PentaTriadPass

namespace Rule30.MovingReel.March.Choice
open Mask (Gates plan)
open Log (Tape)
open Tap (ask drive)
open Toggle (frame boot)
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option Elab.async false

variable {n k j : Nat} {a b q : Bool}

open Rule30.Penta.Counter (Program)
open Rule30.Penta.Triad (Token toggle emit alert)
variable {Q : Type}

/-!
Each requested observation on one child uses input bits determined
only by the parent token and the program. The last query signals
halt and applies the prescribed XOR to the carry.
-/
abbrev Slot (Q : Type) := Option (Rule30.Penta.Triad.Token Q)

def child (p : Program Q) (q : Bool) (t : Slot Q) (i : Nat) : Slot Q :=
  match t with
  | none => none
  | some a => (emit p q a)[i]?

def delta (p : Program Q) : Slot Q → Bool
  | none => false
  | some a => toggle p a

def stop (p : Program Q) : Slot Q → Bool
  | none => false
  | some a => alert p a

structure Probe (Q : Type) where
  index : Fin 3
  bit : Slot Q → Bool

def inspect (p : Program Q) (t : Slot Q) (r : Probe Q) : Query :=
  let f := fun q=>r.bit (child p q t r.index)
  ⟨f false,f true,f true⟩

def finish (p : Program Q) (t : Slot Q) : Query := ⟨stop p t,false,delta p t⟩

variable (p : Program Q) (t : Slot Q) (r : Probe Q) (q : Bool)

theorem check :
    (inspect p t r).out q=r.bit (child p q t r.index) ∧ (inspect p t r).next q=q := by
  cases q <;> simp [inspect,Query.out,Query.next]

theorem complete :
    (finish p t).out q=(stop p t && !q) ∧ (finish p t).next q=(q ^^ delta p t) := by
  cases q <;> simp [finish,Query.out,Query.next]

end Rule30.MovingReel.March.Choice
