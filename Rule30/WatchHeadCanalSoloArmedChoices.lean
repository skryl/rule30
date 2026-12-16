import Rule30.WatchHeadCanalSoloArmedStep

/-! These checks cover every 12-bit suffix at the input.
Both arms are allowed to keep listening. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Armed
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

theorem branchA : Check 32 A 32 [A,B,closed] := by decide +kernel
theorem branchB : Check 32 B 32 [A,B,closed,C,D,F] := by decide +kernel

def Live (x : Row) (j : Int) := Prefix x j 32 A ∨ Prefix x j 32 B
def Launch (x : Row) (j : Int) := Prefix x j 32 C ∨ Prefix x j 32 D ∨ Prefix x j 32 F

variable {x : Row} {j : Int}

theorem Live.options (h : Live x j) :
    Live (run x 11) (j+1) ∨ Present (run x 11) (j+1) true ∨ Launch (run x 11) (j+1) := by
  rcases h with h|h
  · obtain ⟨a,e,f⟩ := h.next branchA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl
    · exact .inl (.inl f)
    · exact .inl (.inr f)
    exact .inr (.inl ⟨f.west,f.packet⟩)
  obtain ⟨a,e,f⟩ := h.next branchB
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (.inl f)
  · exact .inl (.inr f)
  · exact .inr (.inl ⟨f.west,f.packet⟩)
  · exact .inr (.inr (.inl f))
  · exact .inr (.inr (.inr (.inl f)))
  exact .inr (.inr (.inr (.inr f)))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Armed
