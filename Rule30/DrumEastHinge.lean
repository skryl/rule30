import Rule30.DrumEastStore
import Rule30.RecurrentWrite

/-! At tick 153 of the common release, a genuine Rule 30 cell
contains the eastern bit. A comparison toggling only that cell
has the same unread western commands. -/
namespace Rule30.DrumEast.Connect
open DrumMirror.Rail (Held copies check Bounds code)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def incoming (b : Bool) : Nat :=
  if b then 0x33de3145128faebedb6f557a8503df6e438ed4998589870a45c92f5a81
  else 0x2d1e3145128faebedb6f557a8503df6e438ed4998589870a45c92f5a81

def prePlan (b : Bool) : Bounds :=
  if b then [(230,"33331"),(232,"13333"),(233,"33313"),(233,"3113311"),(232,"33313"),(232,"33331"),(233,"33331"),(233,"33331"),(232,"33331"),(230,"13333"),(230,"33331")]
  else [(231,"33133"),(230,"33313"),(233,"33331"),(232,"33331"),(230,"13333"),(230,"33331"),(232,"13333"),(233,"33313"),(233,"3113311"),(232,"33313"),(232,"33331")]

def cone (b : Bool) := evolve (join 1 19 hinge (incoming b)) 10
def result (b f : Bool) := evolve (if f then cone b ^^^ (1 <<< 227) else cone b) 3

def compare (x : Row) (f : Bool) := if f then toggle (run x 10) 218 else run x 10
def beyond (x : Row) (f : Bool) : Row := fun i => run (compare x f) 3 (i-6)

theorem protectedStart : ∀ b,
    check 230 (incoming b) approach (prePlan b) 228 (stored b)=true := by
  decide +kernel

theorem value : ∀ b, (cone b).testBit 227=b := by decide +kernel

variable {x : Row} {ys : List Nat} {b : Bool}

theorem approachReady (h : Held x (route++ys) 228 (stored b)) :
    Held (frame x 11) (hinge::(finish++ys)) 230 (incoming b) := by
  rw [route,List.append_assoc,List.cons_append] at h
  exact h.pass safeApproach (protectedStart b)

theorem normal (x : Row) : beyond x false=frame x 1 := by
  funext i
  rw [beyond,compare,if_neg (by decide),← run_add,frame]
  rfl

theorem transit (h : Held x (hinge::ys) 230 (incoming b)) (f : Bool) :
    run x 10 218=b ∧ Held (beyond x f) ys 223 (result b f) := by
  obtain ⟨p,t⟩ := h.tape.next safeHinge
  have a : Has (run x 10) (-9) 229 (cone b) :=
    (p.append h.data).after (m:=229) 10 (by decide)
  have e : Has (compare x f) (-9) 229 (if f then cone b ^^^ (1 <<< 227) else cone b) := by
    cases f with
    | false => exact a
    | true => exact Recurrent.changed a 227
  refine ⟨(a 227 (by decide)).symm.trans (value b),?_,?_⟩
  · intro i l u
    refine Eq.trans ?_ (t i l u)
    rw [← normal,beyond,beyond]
    apply light_cone
    intro j _ hi
    cases f with
    | false => rfl
    | true => simp [compare,toggle,show j≠218 by omega]
  have g := e.after (m:=223) 3 (by decide)
  intro i hi
  rw [result,g i hi,beyond]
  congr 1
  omega

end Rule30.DrumEast.Connect
