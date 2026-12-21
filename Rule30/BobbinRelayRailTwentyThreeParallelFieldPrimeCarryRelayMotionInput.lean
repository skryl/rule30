import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayMotionPins
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayMotionRun

/-!
Start a signed arithmetic program with the physically generated zero
decision. The active test consumes the old score. After the adapter,
the new count starts at zero with the decision in the live control.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Motion
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic.Store
open Rule30.Complexity
open Positive (Plan Pin)

variable {α : Type}

namespace Input

abbrev Program (α : Type) := List (Flow.Op × Pin α)

def grow : Flow.Op := ⟨fun p => if p.1 then 1 else 2,Prod.fst⟩
def slot (w : Program α) (j : Nat) := w[j]?.getD (grow,Pin.z)
def code (w : Program α) : Code := fun j => (slot w j).1
def data (a : α → Bool) (w : Program α) : Tape :=
  fun j => Positive.load a (slot w j).2
def load (f : Code) (a : Tape) := tape Flag.adapter (stream f a 0)

def seed (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α) :=
  Flag.source a u p (Flag.stock (Flag.age u p) (load (code w) (data a w)))
def board (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α) :=
  RingScan.row (steps (seed a u p w) 2)
def initial (a : α → Bool) (u : Tally.Program α) (p : Plan α) : Cursor :=
  ⟨0,decide (Flag.score a u p=0)⟩
def left (u : Tally.Program α) (p : Plan α) (w : Program α) :=
  Flag.wall u p+5850*w.length

theorem invariant (f : Code) (a : Tape) (k : Nat) : reserve k (load f a)=load f a := by
  have h : fillTrace (stack k) (load f a)=load f a := by
    rw [load,Weight.waiting,unchanged]
  exact (congrArg (reserve k) h.symm).trans (Repeat.unpacked _ _)

theorem align {x a : Tape} {n : Nat} {b : Bool} {f : Code}
    (hn : 2≤n) (h : Running x n (Flag.residue b) b) (l : drop x n=load f a) :
    Contact (steps x 720) (n+994) b f a 0 := by
  obtain ⟨r,q,e⟩ := pass (Flag.balance b) hn h.pulses h.mark l (unchanged f a 0)
  have g : LiveAt (steps x (12*(Flag.boost b+14))) (n+994) ⟨Flag.residue b,b⟩ f a 0 :=
    ⟨r,q,e⟩
  rw [show 720=12*(Flag.boost b+14)+12*Flag.residue b by cases b <;> rfl,steps_add]
  exact g.contact

theorem start (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α) :
    LiveAt (steps (steps (seed a u p w) 2) (Flag.origin u p))
      (Flag.wall u p) (initial a u p) (code w) (data a w) 0 := by
  obtain ⟨r,d⟩ := Flag.deliver (Flag.room u p) (Flag.launch a u p _)
    ((Flag.shape a u p).endAt (Flag.stock (Flag.age u p) (load (code w) (data a w))))
  have c := align (by have hn := Flag.room u p;omega) r d
  rw [←steps_add,show 2+Flag.origin u p=120*(84+Flag.age u p)+720 by unfold Flag.origin;omega,
    steps_add]
  exact ⟨rfl,c.live,c.data⟩

theorem agrees (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α) :
    ∀i<Flag.wall u p,seed a u p w i=Flag.seed a u p [] i := by
  obtain ⟨g,h,t⟩ := Flag.factor (Flag.age u p) (Flag.shape a u p)
  intro i l
  rw [seed,t,invariant,Flag.seed,Flag.build,t,Flag.invariant]
  exact (h.thenDo (Flag.tiles Flag.adapter)).same _ _ i l

theorem tail (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α) :
    drop (steps (seed a u p w) 2) (Flag.wall u p)=shifted (code w) (data a w) 0 := by
  have d := Flag.historyAt (Flag.room u p) (Flag.shape a u p) (Flag.launch a u p)
    (load (code w) (data a w))
  obtain ⟨g,h,t⟩ := Flag.factor (Flag.age u p) (Flag.shape a u p)
  rw [Flag.wall,Rec.split,seed,Flag.warm d (by omega),t,h.endAt,invariant,load,Switch.shifted,
    ←Flag.adapterSize,Switch.load_tail]
  rfl

end Input

end Field.Pair.Prime.SixPulse.Command.Motion
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
