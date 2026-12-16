import Rule30.DrumPitchShadowSlot

/-! An arbitrarily long series of waiting slots. Each reusable route consists of an active slot, d ordinary waiting slots and one releasing slot. -/
namespace Rule30.DrumPitch.Carry.Shadow
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def landing (n : Nat) (y : Bool) : Nat → List Nat
  | 0 => coast n true y
  | d+1 => coast n false y++landing n y d

def length (n d : Nat) := blocks n*(d+2)
def routeWord (n d : Nat) (r t : Bool) := launch n r t++landing n (target r t) d

theorem landingLength (n d : Nat) (y : Bool) :
    (landing n y d).length=3*(blocks n*(d+1)) := by
  induction d with
  | zero => rw [landing,blankLength,Nat.mul_one]
  | succ d ih => rw [landing,List.length_append,blankLength,ih,Nat.mul_succ (blocks n) (d+1)];omega

theorem total (n d : Nat) (r t : Bool) : (routeWord n d r t).length=3*length n d := by
  rw [routeWord,List.length_append,activeLength,landingLength,length,Nat.mul_succ (blocks n) (d+1)]
  omega

variable {x : Row} {ys : List Nat} {r t q b y c : Bool} {n d k : Nat} {s : Mark}

theorem pass (h : Held x (landing n y d++ys) 20 (token y s)) :
    Held (stepBy x (blocks n*(d+1))) ys 20 (send y s) := by
  induction d generalizing x with
  | zero => rw [Nat.mul_one];exact coasting (d:=true) h
  | succ d ih =>
    rw [landing,List.append_assoc] at h
    rw [show blocks n*(d+1+1)=blocks n+blocks n*(d+1) by rw [Nat.mul_succ (blocks n) (d+1),Nat.add_comm],
      stepBy_add]
    exact ih (coasting h)

theorem delivery (h : Held x (routeWord n d r t++ys) 20 (feed q b)) :
    Held (stepBy x (length n d)) ys 20 (result r t q b) := by
  rw [routeWord,List.append_assoc] at h
  have a := pass (collect h)
  rw [← stepBy_add,send,(stored r t q b).1,(stored r t q b).2] at a
  rw [length,Nat.mul_succ (blocks n) (d+1),Nat.add_comm]
  exact a

theorem inside (h : Held x (landing n y d++ys) 20 (token y s)) (l : k≤d) :
    Held (stepBy x (blocks n*k)) (landing n y (d-k)++ys) 20 (token y s) := by
  induction k generalizing x d with
  | zero => rw [Nat.sub_zero,Nat.mul_zero,stepBy_zero];exact h
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [landing,List.append_assoc] at h
      rw [Nat.succ_sub_succ_eq_sub,Nat.mul_succ,Nat.add_comm,stepBy_add]
      exact ih (coasting h) (by omega)

theorem quiet (h : Held x (landing n y d++ys) 20 (token y s)) :
    (∀i,i<5*(n+2) → stepBy x i 11=false) ∧
    (∀k,k<n+2 → ∀r,probe (stepBy x (5*k+col r))=false) := by
  cases d with
  | zero => exact silent (d:=true) h
  | succ d => rw [landing,List.append_assoc] at h;exact silent h

theorem counterfactual
    (h : Held x (routeWord n d r t++ys) 20 (feed (trialQ r c) (trialB r c))) (l : k≤n) :
    Held (stepBy (reverse (stepBy x (5*k+col r))) (remainder n k r+blocks n*(d+1)))
      ys 20 (result r t (trialQ r (!c)) (trialB r (!c))) := by
  rw [routeWord,List.append_assoc] at h
  have a := pass (altered h l)
  rw [send,(stored ..).1,(stored ..).2] at a
  rw [stepBy_add]
  exact a

theorem shadowFlip (h : Held x (landing n y d++ys) 20 (token y (mark y c))) :
    Held (stepBy (toggle x 8) (blocks n*(d+1))) ys 20 (feed y (!c)) := by
  have z : Held (toggle x 8) (landing n y d++ys) 20 (token y (mark y (!c))) := by
    constructor
    · intro i lo hi
      rw [toggle,if_neg (by omega)]
      exact h.tape i lo hi
    intro i hi
    by_cases e : i=8
    · subst i
      rw [toggle,if_pos (by decide),← h.data 8 (by decide),(cells ..).1,(cells ..).1]
      cases c <;> cases y <;> rfl
    rw [toggle,if_neg (by omega),← h.data i hi]
    exact (independent y c ⟨i,hi⟩ e).symm
  have u := pass z
  rw [send,show dueQ y (mark y (!c))=y by cases c <;> cases y <;> rfl,
    show high (mark y (!c))=(!c) by cases c <;> cases y <;> rfl] at u
  exact u

end Rule30.DrumPitch.Carry.Shadow
