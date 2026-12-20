import Rule30.BobbinLogicTailResonanceLaunch
import Rule30.BobbinLogicTailMirrorLatchDispatch

/-! A single slot can select two arbitrary binary source programs.
After the chosen program's first sweep the complete binary tapes
and command phases agree at every subsequent command. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Launch
open Mirror.Latch (writeState state)
open HiddenTile.Ivy.Fifo (Word line table)
set_option Elab.async false

def load (f : Bool → Word) (b : Bool) := writeState 0 (scan 0 (f b))
def run (f : Bool → Word) (b : Bool) := input (load f) b
def date (f : Bool → Word) (b : Bool) := stamp (run f b) (delay b+2)

theorem reset (f : Bool → Word) (b : Bool) :
    read (run f b) (stamp (run f b) (delay b+1))=scan 0 (f b) := by
  rw [run,continuing]
  exact state _ _

theorem complete (f : Bool → Word) (b : Bool) :
    (∃t,line source (run f b) t=[]) ↔ ∃t,line source (f b) t=[] := by
  rw [run,halt,Fifo.halt,Depth.drop _ 1]
  change drains (send 0 (writeState 0 (scan 0 (f b)))) ↔ _
  rw [state]

theorem together (f : Bool → Word) (b : Bool) :
    phase (date f b)=phase (f b).length ∧
    line source (run f b) (date f b)=line source (f b) (f b).length := by
  have y : stamp (f b) 1=(f b).length := by
    change 0+(f b).length=_
    rw [Nat.zero_add]
  rw [date,stamp]
  constructor
  · rw [←scan.write]
    have e := congrArg State.write (reset f b)
    have h : (scan 0 (f b)).write=phase (f b).length := by
      have d := scan.write 0 (f b)
      rw [Nat.zero_add] at d
      exact d
    exact e.trans h
  rw [produced,reset,←y,stamp,produced]
  rfl

private theorem sync (w v : Word) (s t : Nat)
    (h : phase s=phase t ∧ line source w s=line source v t) (k : Nat) :
    phase (s+k)=phase (t+k) ∧ line source w (s+k)=line source v (t+k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have e : table source (s+k)=table source (t+k) := by
      exact congrArg birth ih.1
    rw [←Nat.add_assoc,←Nat.add_assoc t,phase.add,phase.add,ih.1,
      HiddenTile.Ivy.Fifo.tick,HiddenTile.Ivy.Fifo.tick,ih.2,e]
    exact ⟨rfl,rfl⟩

theorem replay (f : Bool → Word) (b : Bool) (k : Nat) :
    phase (date f b+k)=phase ((f b).length+k) ∧
    line source (run f b) (date f b+k)=line source (f b) ((f b).length+k) := by
  exact sync _ _ _ _ (together f b) k

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Launch
