import Rule30.DrumPitchLive

/-! Four settings of two adjacent command fields. The enclosing
register is read in the same way for every setting. -/
namespace Rule30.DrumPitch.Port
open Packet Plan.Packed Stride
open DrumMirror.Rail (Held Tape)
open Two.Feedback.Control.Dense (safe)
open Recurrent (frame)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

def head (u v : Bool) : Nat :=
  if u then if v then 382372 else 120228 else if v then 349604 else 87460

def rest := [379288,518982]
def gate (u v : Bool) := head u v :: rest
def applyBit (u v b : Bool) := u && (b || !v)

def stageOne (u v b : Bool) := evolve (join 1 19 (head u v) (source 5 b)) 13
def first (u v b : Bool) : Nat × String :=
  if u then
    if v then (if b then (12,"33331") else (14,"33331"))
    else (if b then (13,"33313") else (13,"33331"))
  else if v && !b then (14,"33133") else (12,"33331")

def bounds (u v b : Bool) : DrumMirror.Rail.Bounds :=
  if u && (b || !v) then
    if !v && b then [(12,"33313"),(12,"33313")] else [(14,"33331"),(15,"33133")]
  else if !u && !v && b then [(12,"33331"),(13,"31333")]
  else [(13,"33331"),(13,"33331")]

theorem protectedHead : ∀ u v, safe (head u v)=true := by decide +kernel

theorem protectedRest : rest.all safe=true := by
  have z := safeCommands 5
  change (382372::rest).all safe=true at z
  rw [List.all_cons,Bool.and_eq_true] at z
  exact z.2

theorem check : ∀ u v b, elapsed (Stride.parse (first u v b).2)=13 ∧
    checkSteps (stageOne u v b) (first u v b).1 31
      (join 1 19 (head u v) (source 5 b)) (Stride.parse (first u v b).2)=true ∧
    DrumMirror.Rail.check 12 (source 1 (applyBit u v b)) rest (bounds u v b)
      (first u v b).1 (stageOne u v b)=true := by decide +kernel

theorem act {u v b : Bool} {x : Row} {ys : List Nat} (a : Has x (-19) 19 (head u v))
    (d : Has x 0 12 (source 5 b)) (t : Tape (frame x 1) (rest++ys)) :
    Held (jump x) ys 12 (source 1 (applyBit u v b)) := by
  have g := sound (a.append d) (check u v b).2.1
  rw [(check u v b).1] at g
  have p : Held (frame x 1) (rest++ys) (first u v b).1 (stageOne u v b) := by
    refine ⟨t,?_⟩
    intro i l
    rw [g _ l,frame]
    congr 1
    omega
  have z := p.pass protectedRest (check u v b).2.2
  rw [← Recurrent.frame_add,show 1+rest.length=3 by rfl] at z
  exact z

theorem step {u v b : Bool} {x : Row} {ys : List Nat}
    (h : Held x (gate u v++ys) 12 (source 5 b)) :
    Held (jump x) ys 12 (source 1 (applyBit u v b)) := by
  obtain ⟨a,t⟩ := (show Tape x (head u v::(rest++ys)) from h.tape).next (protectedHead u v)
  exact act a h.data t

end Rule30.DrumPitch.Port
