import Rule30.TwoFeedbackFiveFinal
import Rule30.TwoBarringtonAlarm

/-!
A stationary pulse for a formula with signed-literal initialization.
The pin at every physical site and its polarity can be chosen before
the assignment and even the requested answer are known.
-/
namespace Rule30.Two.Barrington.Literal
open Feedback.Five Feedback.Five.Serial
open Pulse.Five (Formula)
variable {α : Type}

def stream (p : Script α) (v : α → Bool) : Input := fun k => read v (p[k]?.getD .low)

theorem prefix_eq (p : Script α) (v : α → Bool) :
    words (stream p v) p.length=p.map (read v) := by
  unfold words
  apply List.ext_getElem (by simp)
  intro i h k
  simp only [List.length_map,List.length_range] at h
  rw [List.getElem_map,List.getElem_range,List.getElem_map,stream,List.getElem?_eq_getElem h]
  rfl

def row (p : Script α) (v : α → Bool) := final (stream p v) p.length 2

def contact (p : Script α) (i : Int) : Pin α :=
  if enable p.length i then p[Serial.source p.length i]?.getD .low else .low

def bias (n : Nat) (i : Int) := final (fun _ => false) n 2 i

theorem literal (p : Script α) (v : α → Bool) (i : Int) :
    row p v i=(bias p.length i ^^ read v (contact p i)) := by
  rw [row,projected,contact,bias]
  cases enable p.length i <;> simp [stream,read]

theorem direct (p : Script α) (v : α → Bool) {k : Nat} (h : k<p.length) :
    row p v (address p.length k)=read v p[k] := by
  rw [row,Serial.direct _ _ _ h,stream,List.getElem?_eq_getElem h];rfl

theorem run (p : Script α) (v : α → Bool) (t : Nat) :
    detector.fires (Rule30.run (row p v) t) ↔
      t=date (position p.length) ∧ runPins v p 2=0 := by
  rw [row,Serial.pulse,prefix_eq];rfl

def tag : Pin α → Pin (Option α)
  | .high => .high
  | .low => .low
  | .ask x => .ask (some x)

def pins (f : Formula α) : Script (Option α) :=
  .ask none :: (compile f .a false).map tag

def assignment (v : α → Bool) (b : Bool) : Option α → Bool
  | none => b
  | some x => v x

def install (f : Formula α) (v : α → Bool) (b : Bool) := row (pins f) (assignment v b)

theorem size (f : Formula α) : (pins f).length=count f := by
  simp [pins,count]

theorem input (f : Formula α) (v : α → Bool) (b : Bool) :
    install f v b (address (count f) 0)=b := by
  rw [install,← size,direct _ _ (by simp [pins])]
  rfl

theorem projected (f : Formula α) (v : α → Bool) (b : Bool) (i : Int) :
    install f v b i=(bias (count f) i ^^ read (assignment v b) (contact (pins f) i)) := by
  rw [install,literal,size]

theorem pulse (f : Formula α) (v : α → Bool) (b : Bool) (t : Nat) :
    detector.fires (Rule30.run (install f v b) t) ↔
      t=date (position (count f)) ∧ f.eval v=b := by
  have e : read (assignment v b) ∘ tag=read v := by
    funext a;cases a <;> rfl
  rw [install,run,size,runPins,pins,List.map_cons,List.map_map,e]
  exact and_congr Iff.rfl (evaluate f v b)

end Rule30.Two.Barrington.Literal
