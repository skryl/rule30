import Rule30.TwoReachMonitorClock
import Rule30.TwoReachFirstDense
import Rule30.TwoBarringtonFiniteEdits

/-!
A physical application to five-state dense clocks. After effective
command cutoffs a matching packet determines the entire moving
left half-line through the eighth packet cell. No periodicity is
assumed for the common future commands.
-/
namespace Rule30.Two.Reach.Monitor
open Feedback.Five
open Feedback.Five.Serial (Input words)
open Recurrent (frame)
open Barrington.Edits (register step_reg)
variable {α : Type}

structure Tape (α : Type) where
  input : α → Input
  seed : α → State
  cutoff : α → Nat
  tail : ∀ x y k, cutoff x≤k → cutoff y≤k → input x k=input y k

def view (x : Row) (k : Nat) : Row :=
  fun i => if i<8 then frame x (3*k) i else false

namespace Tape
variable (t : Tape α)

def row (x : α) := First.Dense.row (t.input x) (t.seed x)
def packetAt (x : α) (k : Nat) := register (t.input x) (t.seed x) k

theorem future {x y : α} {k : Nat} (l : t.cutoff x≤k) (h : t.cutoff y≤k) :
    First.Dense.drop (t.input x) k=First.Dense.drop (t.input y) k :=
  funext fun _ => t.tail x y _ (by omega) (by omega)

theorem window {x y : α} {k : Nat} (l : t.cutoff x≤k) (h : t.cutoff y≤k)
    (e : t.packetAt x k=t.packetAt y k) : view (t.row x) k=view (t.row y) k := by
  have u := (First.Dense.visit (t.input x) (t.seed x) k).2
  have v := (First.Dense.visit (t.input y) (t.seed y) k).2
  change Held (frame (t.row x) (3*k)) _ (t.packetAt x k) at u
  change Held (frame (t.row y) (3*k)) _ (t.packetAt y k) at v
  rw [t.future l h,e] at u
  funext i
  unfold view
  split
  next hi =>
    by_cases b : i<0
    · exact (u.base i b).trans (v.base i b).symm
    have z := (u.data i.toNat (by omega)).symm.trans (v.data i.toNat (by omega))
    rwa [show (0:Int)+↑i.toNat=i by omega] at z
  rfl

def orbit (probe : Nat → Row → Bool) : Orbit α (Fin 5) where
  cutoff := t.cutoff
  state := t.packetAt
  signal := fun x k => probe k (view (t.row x) k)
  follows x y k l h e := by
    constructor
    · rw [t.window l h e]
    unfold packetAt at *
    rw [step_reg,step_reg,t.tail _ _ _ l h,e]

theorem decision (probe : Nat → Row → Bool) :
    ∃ (u : List α) (a : ((t.orbit probe).monitor (Orbit.full _)).Advice u),
      u.length≤5 ∧ ∀ x, Device.answer a x=true ↔ ∃ k, probe k (view (t.row x) k)=true :=
  Orbit.finite _

end Tape
end Rule30.Two.Reach.Monitor
