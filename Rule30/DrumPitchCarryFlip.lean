import Rule30.DrumPitchCarryGroup

/-! A counterfactual intervention on the active lamp restores the paired label by the next block. Unread commands survive. -/
namespace Rule30.DrumPitch.Carry
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Stride
open Recurrent (translate)

def prior (c : Bool) : Fin 5 := if c then 4 else 3
def post (c : Bool) : Fin 5 := if c then 1 else 2

def changed (x : Row) := toggle (run x 8) 11
def revise (x : Row) : Row := fun i => run (changed x) 5 (i-6)
def reverse (x : Row) : Row := fun i => run (changed x) 31 (i-18)

def edit (b : Bool) := EdgeTrain.edit (flash (prior b)) 22 (!b)
def late (b : Bool) := evolve (edit b) 5
def width (b : Bool) := if b then 29 else 26
def len (b : Bool) := if b then 21 else 19
def start (b : Bool) := Stride.parse (if b then "3131" else "3311")
def stop (b : Bool) := Stride.parse (if b then "131" else "311")
def route (b : Bool) : DrumMirror.Rail.Bounds :=
  if b then [(22,"33331"),(22,"33313")] else [(18,"33331"),(21,"33313")]

theorem checks : ∀ b : Bool, elapsed (start b)=8 ∧
    checkSteps (flash (prior b)) (width b) 39 (join 1 19 153202 (label (prior b))) (start b)=true ∧
    elapsed (stop b)=5 ∧ checkSteps (late b) (len b) (width b) (edit b) (stop b)=true ∧
    DrumMirror.Rail.check 20 (label (post b)) [153202,153202] (route b) (len b) (late b)=true :=
  by decide +kernel

theorem guarded : safe 153202=true ∧ ([153202,153202] : List Nat).all safe=true := by
  have h : ([153202,153202,153202] : List Nat).all safe=true := safePlain 1
  rw [List.all_cons,Bool.and_eq_true] at h
  exact h

variable {b : Bool} {x : Row} {ys : List Nat}

theorem emit (h : Held x (plain 1++ys) 20 (label (prior b))) : probe x=b := by
  have u : DrumMirror.Rail.Tape x (153202::153202::153202::ys) := h.tape
  have z := ((u.next single).1.append h.data).after (m:=23) 8 (by decide)
  refine (z 22 (by decide)).symm.trans ?_
  cases b <;> decide +kernel

theorem first (h : Held x (plain 1++ys) 20 (label (prior b))) :
    Held (revise x) ([153202,153202]++ys) (len b) (late b) := by
  have u : DrumMirror.Rail.Tape x (153202::153202::153202::ys) := h.tape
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
  have e : changed x=EdgeTrain.put (run x 8) 11 (!b) := by
    funext j
    rw [changed,toggle,EdgeTrain.put]
    split
    · subst j;exact congrArg Bool.not (emit h)
    rfl
  have t : Has (changed x) (-11) (width b) (edit b) := by
    rw [e]
    exact DrumMirror.replace r 22 (!b)
  have z := sound t (checks b).2.2.2.1
  rw [(checks b).2.2.1] at z
  intro i l
  rw [z _ l,revise]
  congr 1
  omega

theorem swap (h : Held x (plain 1++ys) 20 (label (prior b))) :
    Held (reverse x) ys 20 (label (post b)) := by
  have u := (first h).pass guarded.2 (checks b).2.2.2.2
  have a : frame (revise x) 2=reverse x := by
    funext i
    unfold frame revise reverse
    rw [translate,← run_add]
    congr 1
    omega
  rw [show ([153202,153202] : List Nat).length=2 by rfl,a] at u
  exact u

end Rule30.DrumPitch.Carry
