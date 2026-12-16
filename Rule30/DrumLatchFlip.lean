import Rule30.DrumLatchBlock
import Rule30.RecurrentWrite

/-! Reversing just the lamp at the first block exchanges the complete
two packet encodings for the next block. Every unread command survives. -/
namespace Rule30.DrumLatch
open Packet Plan.Packed Stride
open Recurrent (frame toggle translate)
open DrumMirror.Rail (Held)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def changed (x : Row) := toggle (run x 8) 2
def revise (x : Row) : Row := fun i => run (changed x) 5 (i-6)
def reverse (x : Row) : Row := fun i => run (changed x) 31 (i-18)

def edit (b : Bool) := EdgeTrain.edit (launch 0 b) 13 (!b)
def late (b : Bool) := evolve (edit b) 5
def width (b : Bool) := if b then 20 else 18
def len (b : Bool) := if b then 12 else 10
def start (b : Bool) := Stride.parse (if b then "3131" else "3311")
def stop (b : Bool) := Stride.parse (if b then "131" else "311")
def route (b : Bool) : DrumMirror.Rail.Bounds :=
  if b then [(15,"13333"),(14,"1133311")] else [(10,"33331"),(11,"33313")]

theorem checks : ∀ b : Bool, elapsed (start b)=8 ∧
    checkSteps (launch 0 b) (width b) 30 (join 1 19 176065 (source 0 b)) (start b)=true ∧
    elapsed (stop b)=5 ∧ checkSteps (late b) (len b) (width b) (edit b) (stop b)=true ∧
    DrumMirror.Rail.check 11 (source 1 (!b)) [450835,278988] (route b) (len b) (late b)=true :=
  by decide +kernel

theorem guarded : safe 176065=true ∧ ([450835,278988] : List Nat).all safe=true := by
  have h : ([176065,450835,278988] : List Nat).all safe=true := safeCommands 0
  rw [List.all_cons,Bool.and_eq_true] at h
  exact h

variable {b : Bool} {x : Row} {ys : List Nat}

theorem emit (h : Held x (cmd 0++ys) 11 (source 0 b)) : light x=b := by
  rw [lit h]
  cases b <;> decide

theorem first (h : Held x (cmd 0++ys) 11 (source 0 b)) :
    Held (revise x) ([450835,278988]++ys) (len b) (late b) := by
  have u : DrumMirror.Rail.Tape x (176065::450835::278988::ys) := h.tape
  obtain ⟨p,g⟩ := u.next guarded.1
  constructor
  · intro i lo hi
    refine Eq.trans ?_ (g i lo hi)
    change run (changed x) 5 (i-6)=run x 13 (i-6)
    rw [show 13=8+5 by rfl,run_add]
    apply light_cone
    intro j _ high
    rw [changed,toggle,if_neg (by omega)]
  have r := sound (p.append h.data) (checks b).2.1
  rw [(checks b).1] at r
  have e : changed x=EdgeTrain.put (run x 8) 2 (!b) := by
    funext j
    rw [changed,toggle,EdgeTrain.put]
    split
    · subst j;exact congrArg Bool.not (emit h)
    rfl
  have t : Has (changed x) (-11) (width b) (edit b) := by
    rw [e]
    exact DrumMirror.replace r 13 (!b)
  have z := sound t (checks b).2.2.2.1
  rw [(checks b).2.2.1] at z
  intro i l
  rw [z _ l,revise]
  congr 1
  omega

theorem swap (h : Held x (cmd 0++ys) 11 (source 0 b)) :
    Held (reverse x) ys 11 (source 1 (!b)) := by
  have u := (first h).pass guarded.2 (checks b).2.2.2.2
  have a : frame (revise x) 2=reverse x := by
    funext i
    unfold frame revise reverse
    rw [translate,← run_add]
    congr 1
    omega
  rw [show ([450835,278988] : List Nat).length=2 by rfl,a] at u
  exact u

end Rule30.DrumLatch
