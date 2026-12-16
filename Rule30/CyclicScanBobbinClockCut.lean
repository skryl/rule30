import Rule30.CyclicScanBobbinClockOrbit

/-! The initial high at position four selects the seven-generation orbit. Deleting just this one literal site causes the list of ones to vanish after 29 generations. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clock42
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def remainder : Word := (seed 0).drop 5

def contact (b : Bool) := [false,false,false,false,b] ++ remainder

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

theorem started : contact true=seed 0 := by decide +kernel

theorem muted : scan 0 (contact false)=⟨0,(tip 0).tail⟩ := by decide +kernel

theorem empty : (turns ⟨0,(tip 0).tail⟩ 29).ones=[] := by decide +kernel

theorem exhaustion (b : Bool) : (∃t,line source (contact b) t=[]) ↔ b=false := by
  cases b
  · exact iff_of_true ((halt _).mpr (by rw [muted]; exact ⟨29,empty⟩)) rfl
  rw [started]
  exact iff_of_false (fun ⟨t,h⟩ => forever 0 t h) (by decide)

end Rule30.ForwardLoom.Bobbin.Fifo.Clock42
