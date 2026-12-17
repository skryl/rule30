import Rule30.BobbinSeamWord

/-! Actual generated phase-three commands and a necessary change of controller. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

variable {x y z C : Tape} {p q : Digit} {j k m n : Nat}

def startup : Tape := [0,1,4,4,4,1]
def short : Tape := [3,3,2]
def long : Tape := [3,3,2,3]

theorem made :
    act left startup=startup ∧ below left startup=short++long ∧
    act right startup=startup ∧ below right startup=long++short := by
  decide +kernel

theorem exchanged :
    send 1 short=⟨3,[4]⟩ ∧ send 3 long=⟨1,[1]⟩ ∧
    send 1 (short++long)=⟨1,[4,1]⟩ ∧
    send 3 (long++short)=⟨3,[1,4]⟩ := by
  decide +kernel

/-- Delete one of the first two generated threes. All later tags shift. -/
theorem suppress :
    send 1 ([3,2]++long)=⟨0,[3,0]⟩ ∧ send 3 ([3,2,3]++short)=⟨2,[0,3]⟩ := by
  decide +kernel

theorem entry (a : Supplies p C) : act C startup=[1,4,4,4,1,p] := by
  change act C (startup++[p,3,4,3])=[1,4,4,4,1,p]++[3,4,3,0] at a
  rw [Action.extend] at a
  exact List.append_inj_left a (Action.length C startup)

theorem different (a : Supplies p x) (b : Supplies q y) (d : p≠q) : x≠y := by
  intro e
  subst y
  have z := (entry a).symm.trans (entry b)
  simp at z
  exact d z

theorem sixthLeft (a : Supplies 1 C) (n : Nat) :
    turns ⟨0,rep left n++C⟩ 6=⟨1,rep (short++long) n++below C startup⟩ := by
  obtain ⟨f,g⟩ := Scale.copies ⟨made.1,made.2.1⟩ n
  have h := Scale.joined (p:=0) (q:=1) (u:=C) f
    (show 0::act C startup=startup++[1] by rw [entry a];rfl)
  rw [g] at h
  exact h

theorem sixthRight (a : Supplies 3 C) (n : Nat) :
    turns ⟨0,rep right n++C⟩ 6=⟨3,rep (long++short) n++below C startup⟩ := by
  obtain ⟨f,g⟩ := Scale.copies made.2.2 n
  have h := Scale.joined (p:=0) (q:=3) (u:=C) f
    (show 0::act C startup=startup++[3] by rw [entry a];rfl)
  rw [g] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
