import Rule30.ForwardLoomBobbinDuet

/-! The branch signal crosses the first register between two selectors.
Both selectors can install arbitrary new words. The stationary phase
at the operand is replaced by one of two histories, chosen by the
second register. Each history regenerates the first register. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Duet
open Action (act below rep)
open Scale (inlet outlet middle5 fork west east adapter selected)
open Scale.Short (Maps)

def arrive : Tape := [1,1,0,0,0,3,1,2,2,4,3,4,3,1,1,1,3,3,1,2,1,1,0,0,0,1,1,0,0,3,3]
def leave : Tape := [3,1,0,3,3,1,0,0,2,1,1,1,1,0,1,0,1,1,0,0,0,1,1,1]
def port (b : Bool) : Tape := if b then [0,0,0,0,4] else [3,0,2,4,1]
def choose (c d : Control) : Control :=
  ⟨west++fork c.left d.left++arrive, leave++fork c.right d.right++east⟩

theorem adapters (b : Bool) :
    Maps (middle5 b) (port b) arrive [] ∧ Maps (port b) (middle5 b) leave [] ∧
    Maps (port b) (port b) [1] [1] := by
  unfold Maps
  cases b <;> decide +kernel

theorem bypass (b : Bool) (m : Nat) :
    Maps (middle5 b) (middle5 b) (arrive++units m++leave) (units m) := by
  obtain ⟨a,d,e⟩ := adapters b
  have g : Maps (port b) (port b) (units m) (units m) := Scale.copies e m
  have h := (a.join g).join d
  rw [List.nil_append,List.append_nil] at h
  exact h

theorem picks (b : Bool) (m : Nat) (c d : Control) :
    Maps (inlet b) (outlet b) (slot (choose c d) m) (slot (if b then d else c) m) := by
  have f : Maps (inlet b) (middle5 b) west [] := ⟨(adapter b).1,(adapter b).2.1⟩
  have g : Maps (middle5 b) (outlet b) east [] := (adapter b).2.2
  have t (a z : Tape) :
      Maps (middle5 b) (middle5 b) (fork a z) (if b then z else a) :=
    selected b a z
  have h := (((f.join (t c.left d.left)).join (bypass b m)).join
    (t c.right d.right)).join g
  cases b <;> simpa only [slot,choose,List.append_assoc,List.nil_append,List.append_nil] using h

theorem yes (c d : Control) (m n : Nat) :
    turns ⟨0,slot (choose c d) m++rep Scale.block n⟩ 5=
      ⟨0,slot c m++rep Scale.ring n⟩ := by
  have a := picks false m c d
  have e := Scale.copies Scale.active n
  have f : 0::act (rep Scale.block n) (outlet false)=inlet false++[0] := by rw [e.1];rfl
  have z := Scale.joined a.1 f
  rw [a.2,e.2] at z
  exact z

theorem no (c d : Control) (m : Nat) :
    turns ⟨2,slot (choose c d) m++Scale.remnant⟩ 5=⟨3,slot d m++[3,3]⟩ := by
  have f : 2::act Scale.remnant (outlet true)=inlet true++[3] ∧
      below Scale.remnant (outlet true)=[3,3] := by decide +kernel
  have a := picks true m c d
  have z := Scale.joined a.1 f.1
  rw [a.2,f.2] at z
  exact z

end Rule30.ForwardLoom.Bobbin.Fifo.Duet
