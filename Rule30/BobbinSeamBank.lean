import Rule30.BobbinSeamChoice

/-! The inserted cells are in the ordinary binary queue, with no edit or injected phase. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

open HiddenTile.Ivy.Fifo (Word line)

variable {w w' : Word} {t : Nat} {x y z C : Tape} {p q : Digit} {j k m n : Nat}

def bankAt (a b : Bool) := 1166+80*(a.toNat+b.toNat)

theorem first (a b : Bool) :
    (line source (input a b) 75).head?=some a ∧
    (line source (input a b) 80).head?=some b := by
  have e (j : Nat) (l : j<160) (p : Bool)
      (u : (input a b)[j]?=some p) : (line source (input a b) j).head?=some p := by
    obtain ⟨d,h⟩ := offset (input a b) (input a b) [] 0 j (List.append_nil _).symm
      (by rw [(layout _ _).1];exact l)
    rw [Nat.zero_add] at d h
    cases m : line source (input a b) j with
    | nil => contradiction
    | cons c z =>
      rw [m,u] at h
      exact congrArg some (show c=p from h)
  exact ⟨e _ (by decide) _ (by rw [literals];rfl),
    e _ (by decide) _ (by rw [literals];rfl)⟩

theorem handoffAt (a b : Bool) : read (input a b) (bankAt a b)=verdict (a.toNat+b.toNat) := by
  have h : (look 12 0 (bankAt a b) (input a b)).map (scan (phase (bankAt a b)))=
      some (verdict (a.toNat+b.toNat)) := by
    cases a <;> cases b <;> decide +kernel
  cases e : look 12 0 (bankAt a b) (input a b) with
  | none => rw [e] at h;cases h
  | some v =>
    have d := look.correct (w:=input a b) (t:=0) rfl e
    rw [Nat.zero_add] at d
    rw [read,d]
    rw [e] at h
    exact Option.some.inj h

theorem real (a b : Bool) :
    read (input a b) (bankAt a b)=steps (turns (read (input a b) 0) 10) 3 := by
  rw [handoffAt,show read (input a b) 0=scan 0 (input a b) from rfl,
    (layout a b).2,increase,Nat.zero_add]

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
