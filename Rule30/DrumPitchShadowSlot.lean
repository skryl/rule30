import Rule30.DrumPitchShadowQuiet

/-! Active slots capture a selected lamp. Each waiting slot either stores its bit in the same shadow cell again or delivers it to the next input. -/
namespace Rule30.DrumPitch.Carry.Shadow
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def blocks (n : Nat) := 5*(n+1)+10
def launch (n : Nat) (r t : Bool) := plain (5*(n+1))++enter r t
def coast (n : Nat) (d y : Bool) := plain (5*(n+2))++deck d y

theorem activeLength (n : Nat) (r t : Bool) : (launch n r t).length=3*blocks n := by
  rw [launch,List.length_append,lengths,sizeEnter,blocks];omega

theorem blankLength (n : Nat) (d y : Bool) : (coast n d y).length=3*blocks n := by
  rw [coast,List.length_append,lengths,sizeDeck,blocks];omega

variable {x : Row} {ys : List Nat} {r t q b f d y c : Bool} {n k : Nat} {s : Mark}

theorem collect (h : Held x (launch n r t++ys) 20 (feed q b)) :
    Held (stepBy x (blocks n)) ys 20 (token (target r t) (capture r t q b)) := by
  rw [launch,List.append_assoc] at h
  rw [blocks,stepBy_add]
  exact load (rotate (f:=true) h)

theorem wait (h : Held x (plain (5*(n+1))++ys) 20 (blank f y s)) :
    Held (stepBy x (5*(n+1))) ys 20 (middle s) := by
  induction n generalizing x f with
  | zero => exact advance h
  | succ n ih =>
    rw [show 5*(n+1+1)=5+5*(n+1) by omega,plain_add,List.append_assoc] at h
    rw [show 5*(n+1+1)=5+5*(n+1) by omega,stepBy_add]
    exact ih (f:=false) (advance h)

theorem coasting (h : Held x (coast n d y++ys) 20 (token y s)) :
    Held (stepBy x (blocks n)) ys 20 (exit d y s) := by
  rw [coast,List.append_assoc] at h
  rw [show blocks n=5*(n+2)+5 by unfold blocks;omega,stepBy_add]
  exact unload (wait (f:=true) (y:=y) h)

theorem inspect (h : Held x (coast n d y++ys) 20 (token y s)) (l : k<n+2) :
    ∃f zs,Held (stepBy x (5*k)) (plain 5++zs) 20 (blank f y s) := by
  rw [coast,List.append_assoc] at h
  cases k with
  | zero =>
    rw [Nat.mul_zero,stepBy_zero]
    rw [show 5*(n+2)=5+5*(n+1) by omega,plain_add,List.append_assoc] at h
    exact ⟨true,_,h⟩
  | succ k =>
    rw [show 5*(n+2)=5*(k+1)+(5+5*(n-k)) by omega,plain_add,plain_add 5,
      List.append_assoc,List.append_assoc] at h
    exact ⟨false,_,wait (f:=true) (y:=y) h⟩

theorem silent (h : Held x (coast n d y++ys) 20 (token y s)) :
    (∀i,i<5*(n+2) → stepBy x i 11=false) ∧
    (∀k,k<n+2 → ∀r,probe (stepBy x (5*k+col r))=false) := by
  constructor
  · intro i l
    obtain ⟨f,zs,g⟩ := inspect (k:=i/5) h (by omega)
    have w := pinLow g (i%5) (by omega)
    rw [← stepBy_add,show 5*(i/5)+i%5=i by omega] at w
    exact w
  intro k l r
  obtain ⟨f,zs,g⟩ := inspect h l
  rw [stepBy_add]
  exact darkAt g r

def remainder (n k : Nat) (r : Bool) := 4-col r+5*(n-k)+10

theorem altered (h : Held x (launch n r t++ys) 20 (feed (trialQ r c) (trialB r c))) (l : k≤n) :
    Held (stepBy (reverse (stepBy x (5*k+col r))) (remainder n k r))
      ys 20 (token (target r t) (capture r t (trialQ r (!c)) (trialB r (!c)))) := by
  rw [launch,List.append_assoc] at h
  obtain ⟨f,g⟩ := openAt l h
  have a := before r g
  have e : plain (5-col r)=plain 1++plain (4-col r) := by
    rw [← plain_add,show 5-col r=1+(4-col r) by cases r <;> decide]
  rw [trialLabel,e,List.append_assoc] at a
  have z := (swap a).pass (safePlain _) (afterSwap r c)
  rw [lengths] at z
  rw [remainder,stepBy_add,stepBy_add,stepBy_add x]
  exact load (waitMore z)

end Rule30.DrumPitch.Carry.Shadow
