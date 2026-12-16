import Rule30.DrumPitchDuplexFlip

/-! Compose a complete slot, with a diagnostic flip allowed at any one of the live samples. The last five blocks select the next orientation and register format. -/
namespace Rule30.DrumPitch.Carry.Duplex
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def blocks (n : Nat) := 5*(n+2)
def train (g : Mode) (n : Nat) := copies (cmd (repeatMode g)) n
def script (g : Mode) (n : Nat) (a r : Bool) := cmd g++(train g n++dock a r)
def which (g : Mode) (k : Nat) := if k=0 then g else repeatMode g

theorem trainLength (g : Mode) (n : Nat) : (train g n).length=15*n := by
  unfold train
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,List.length_append,sizeCmd,ih];omega

theorem total (g : Mode) (n : Nat) (a r : Bool) : (script g n a r).length=3*blocks n := by
  rw [script,List.length_append,List.length_append,sizeCmd,trainLength,sizeDock,blocks];omega

theorem unfoldTrain (g : Mode) (n : Nat) : train g (n+1)=cmd (repeatMode g)++train g n := rfl

theorem trainSplit (g : Mode) (k d : Nat) : train g (k+d)=train g k++train g d :=
  DrumMirror.Rail.splitCopies _ _ _

theorem readyWord : ∀g u,source (repeatMode g) u=core u := by decide +kernel

theorem enabled : ∀g,lit (repeatMode g)=lit g ∧ active (repeatMode g)=false := by decide +kernel

theorem enabledAt (g : Mode) (k : Nat) :
    lit (which g k)=lit g ∧ active (which g k)=(decide (k=0) && active g) := by
  cases k with
  | zero => simp [which]
  | succ k => simp [which,(enabled g).1,(enabled g).2]

variable {x : Row} {ys : List Nat} {u : Data} {g : Mode} {a r : Bool} {n k : Nat}

theorem repeatGroups (h : Held x (train g n++ys) 20 (core u)) :
    Held (stepBy x (5*n)) ys 20 (core u) := by
  induction n generalizing x with
  | zero => rw [Nat.mul_zero,stepBy_zero];exact h
  | succ n ih =>
    rw [unfoldTrain,List.append_assoc,← readyWord g u] at h
    rw [show 5*(n+1)=5+5*n by omega,stepBy_add]
    exact ih (shiftGroup h)

theorem finish (h : Held x (train g n++(dock a r++ys)) 20 (core u)) :
    Held (stepBy x (5*n+5)) ys 20 (dest a r u) := by
  rw [stepBy_add]
  exact transition (repeatGroups h)

theorem ordinary (h : Held x (script g n a r++ys) 20 (source g u)) :
    Held (stepBy x (blocks n)) ys 20 (dest a r u) := by
  rw [script,List.append_assoc,List.append_assoc] at h
  rw [show blocks n=5+(5*n+5) by unfold blocks;omega,stepBy_add]
  exact finish (shiftGroup h)

theorem before (h : Held x (script g n a r++ys) 20 (source g u)) (l : k≤n) :
    Held (stepBy x (5*k)) (cmd (which g k)++(train g (n-k)++(dock a r++ys)))
      20 (source (which g k) u) := by
  rw [script,List.append_assoc,List.append_assoc] at h
  cases k with
  | zero => rw [Nat.mul_zero,stepBy_zero,Nat.sub_zero];exact h
  | succ k =>
    have a0 := shiftGroup h
    rw [show train g n=train g (k+(n-(k+1)+1)) by congr 1;omega,trainSplit,
      unfoldTrain,List.append_assoc,List.append_assoc] at a0
    have v := repeatGroups a0
    rw [← stepBy_add,show 5+5*k=5*(k+1) by omega,← readyWord g u] at v
    exact v

theorem altered (h : Held x (script g n a r++ys) 20 (source g u)) (l : k≤n)
    (e : lit g=true) :
    Held (stepBy (reverse (stepBy x (5*k+4))) (5*(n-k)+5)) ys 20 (dest a r (invert u)) := by
  have z := flip (before h l) ((enabledAt ..).1.trans e)
  rw [stepBy_add x]
  exact finish z

end Rule30.DrumPitch.Carry.Duplex
