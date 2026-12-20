import Rule30.BobbinLogicTailSwitchMachine
import Rule30.ForwardLoomBobbinDepth
import Rule30.ForwardLoomBobbinSuffixInput

/-! A final read gives an intrinsic source outcome for an arbitrarily
long finite fold. A true register drains the binary tape. A false
register enters the phase-four surviving sector. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch.Nest
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 18000

def signal (b : Bool) : Tape := if b then [] else [2]
def judge : Code := ⟨opening ++ pair signal,closing,guard []⟩

theorem result (b : Bool) :
    turns (machine judge b []) 22 = ⟨4,signal b⟩ := by
  have h := period (issued (pair_ok b signal)) []
  simpa only [machine,judge,core,slot,lead,endBit,encode,List.flatMap_nil,
    List.append_nil,List.append_assoc] using h

def fold : List Instruction → Bool → Bool
  | [],b => b
  | a::v,b => fold v (a.gate b a.operand)

theorem more (v : List Instruction) (b : Bool) : evolve v b [] = (fold v b,[]) := by
  induction v generalizing b with
  | nil => rfl
  | cons a v ih => exact ih (a.gate b a.operand)

theorem computed (v : List Instruction) (b : Bool) :
    turns (machine (plan judge v) b []) (44*v.length+22) = ⟨4,signal (fold v b)⟩ := by
  have h := after judge v [] b []
  rw [List.append_nil,more,plan] at h
  rw [turns.add,h]
  exact result _

theorem decision (b : Bool) : drains ⟨4,signal b⟩ ↔ b=true := by
  cases b
  · constructor
    · rintro ⟨n,e⟩
      exact False.elim (Depth.survives [2] (by simp [Depth.Open]) n e)
    intro e
    contradiction
  exact ⟨fun _ => rfl,fun _ => ⟨0,rfl⟩⟩

/-- All times refer to one run of the fixed five appendants. -/
theorem halts (v : List Instruction) (b : Bool) :
    (∃t,line source (seed judge v b []) t=[]) ↔ fold v b = true := by
  rw [Fifo.halt,seed,Energy.install]
  exact (Suffix.preserve (computed v b)).trans (decision _)

theorem continues (v : List Instruction) (b : Bool) (h : fold v b=false) (t : Nat) :
    line source (seed judge v b []) t≠[] := by
  intro g
  have y := (halts v b).mp ⟨t,g⟩
  rw [h] at y
  contradiction

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch.Nest
