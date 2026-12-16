import Rule30.DrumPitchCarryFlip

/-! Exact ordinary slot and the paired single-cell intervention. All four independent entrance states share the same tape. -/
namespace Rule30.DrumPitch.Carry
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def span (n : Nat) := 5*(n+1)+5
def script (n : Nat) (r t : Bool) := plain (5*(n+1))++closeWord r t
def leftBlocks (n k : Nat) (r : Bool) := 4-col r+5*(n-k)+5
def trialQ (r c : Bool) := if c then r else !r
def trialB (r c : Bool) := if c then true else r

theorem total (n : Nat) (r t : Bool) : (script n r t).length=3*span n := by
  rw [script,List.length_append,lengths,size,span];omega

theorem trialBit : ∀r c,bit r (trialQ r c) (trialB r c)=c := by decide +kernel

theorem trialLabel : ∀r c,atLamp r (trialQ r c) (trialB r c)=prior c := by decide +kernel

def rest (r c : Bool) : DrumMirror.Rail.Bounds :=
  if r then
    if c then [(21,"33313"),(20,"33133"),(20,"33331"),(22,"33331"),(22,"33313"),(24,"31333")]
    else [(20,"33133"),(20,"33331"),(22,"33331"),(22,"33313"),(24,"31333"),(24,"33331")]
  else []

theorem afterSwap : ∀r c,DrumMirror.Rail.check 20 (openLabel (trialQ r (!c)) (trialB r (!c)))
    (plain (4-col r)) (rest r c) 20 (label (post c))=true := by decide +kernel

variable {q b r t c : Bool} {x : Row} {ys : List Nat} {n k : Nat}

theorem finish (h : Held x (closeWord r t++ys) 20 (openLabel q b)) :
    Held (stepBy x 5) ys 20 (result r t q b) := by
  have z := h.pass (safeClose r t) (closes r t q b)
  rw [size] at z
  exact z

theorem slot (h : Held x (script n r t++ys) 20 (feed q b)) :
    Held (stepBy x (span n)) ys 20 (result r t q b) := by
  rw [script,List.append_assoc] at h
  rw [span,stepBy_add]
  exact finish (rotate (f:=true) h)

theorem altered (h : Held x (script n r t++ys) 20 (feed (trialQ r c) (trialB r c))) (l : k≤n) :
    Held (stepBy (reverse (stepBy x (5*k+col r))) (leftBlocks n k r))
      ys 20 (result r t (trialQ r (!c)) (trialB r (!c))) := by
  rw [script,List.append_assoc] at h
  obtain ⟨f,g⟩ := openAt l h
  have a := before r g
  have e : plain (5-col r)=plain 1++plain (4-col r) := by
    rw [← plain_add,show 5-col r=1+(4-col r) by cases r <;> decide]
  rw [trialLabel,e,List.append_assoc] at a
  have z := (swap a).pass (safePlain _) (afterSwap r c)
  rw [lengths] at z
  rw [leftBlocks,stepBy_add,stepBy_add,stepBy_add x]
  exact finish (waitMore z)

end Rule30.DrumPitch.Carry
