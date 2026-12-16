import Rule30.TagRelayApexSpoolFeedback
import Rule30.TagRelayApexSpoolAlarm

/-! The cold word 010 repeatedly writes 0110. The second high
bit of that generated word is itself the next 0110 decision.
Suppressing it once, on any lap, forces the first empty queue
exactly eight visits after that decision. -/
namespace Rule30.TagRelay.Apex.Pin.Spool
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Serial (Edits)
open Retry (sent delivered)
set_option Elab.async false

def orbit (n : Nat) : Nibble :=
  [15,3,15,15,9,8,11,11,3,15,9,9,14,14,8,12][n%16]!

def lap (k : Nat) := 16*k
def erase (k : Nat) : Edits := fun n => if n=lap k+5 then some false else none
def loss (k : Nat) := Retry.tick (lap k+5)

theorem first : tape 0 15=Tag.bits "010" := rfl

theorem allowed (k : Nat) : Legal (erase k) := by
  apply erasures
  intro n
  unfold erase
  split <;> decide

theorem turning (k : Nat) (n : Nat) :
    cursor (lap k+n)=cursor n ∧ orbit (lap k+n)=orbit n := by
  constructor
  · apply Fin.ext
    change (16*k+n)%4=n%4
    omega
  unfold orbit lap
  rw [Nat.mul_add_mod]

theorem recurrence (n : Nat) : state 15 Serial.quiet n=orbit n := by
  have recurs : ∀j : Nibble,
      advance (cursor j.val) (orbit j.val) (sense (orbit j.val))=orbit (j.val+1) := by
    decide +kernel
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state,ih]
    have a := recurs ⟨n%16,by omega⟩
    have b : cursor (n%16)=cursor n := by apply Fin.ext;change n%16%4=n%4;omega
    dsimp only at a
    rw [b] at a
    unfold orbit at a
    rw [Nat.mod_mod,show (n%16+1)%16=(n+1)%16 by omega] at a
    exact a

theorem orbit_live (n : Nat) : orbit n≠5 := by
  have z := (by decide +kernel : ∀j : Nibble,orbit j.val≠5) ⟨n%16,by omega⟩
  dsimp only [orbit] at z
  rwa [Nat.mod_mod] at z

theorem before_loss (k j : Nat) (h : j≤lap k+5) : state 15 (erase k) j=orbit j := by
  rw [←recurrence]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [state,state,ih (by omega),erase,if_neg (by omega)]
    rfl

def branch (j : Nat) : Nibble :=
  if j<8 then [8,14,0,7,0,2,3,0][j]! else 5

theorem path (k j : Nat) : state 15 (erase k) (lap k+5+j)=branch j := by
  induction j with
  | zero => rw [Nat.add_zero,before_loss _ _ (by omega),(turning _ _).2];rfl
  | succ j ih =>
    rw [←Nat.add_assoc,state,ih,erase,show lap k+5+j=lap k+(5+j) by omega,(turning _ _).1,
      show (if lap k+(5+j)=lap k+5 then some false else none)=
        (if j=0 then some false else none) by split <;> split <;> first | rfl | omega]
    by_cases a : j<8
    · exact (by decide +kernel : ∀r : Fin 8,
        advance (cursor (5+r.val)) (branch r.val)
          ((if r.val=0 then some false else none).getD (sense (branch r.val)))=
            branch (r.val+1)) ⟨j,a⟩
    rw [if_neg (by omega),branch,if_neg a,branch,if_neg (by omega)]
    exact (by decide +kernel : ∀c : Cursor,advance c 5 (sense 5)=5) _

theorem drained (k n : Nat) : state 15 (erase k) n=5 ↔ lap k+13≤n := by
  by_cases h : n≤lap k+5
  · rw [before_loss _ _ h]
    exact iff_of_false (orbit_live n) (by omega)
  let j := n-(lap k+5)
  have a : n=lap k+5+j := by unfold j;omega
  rw [a,path]
  by_cases b : j<8
  · exact iff_of_false ((by decide +kernel : ∀r : Fin 8,branch r.val≠5) ⟨j,b⟩) (by omega)
  rw [branch,if_neg b]
  exact iff_of_true rfl (by omega)

variable {x : Row}

theorem live (g : Prepared x 15) (t : Nat) : ¬Stamp.detector.fires (run x t) := by
  rw [←Lamp.raw,Register.detect (installed g)]
  rintro ⟨n,_,h⟩
  exact orbit_live n ((recurrence n).symm.trans h)

theorem first_empty (g : Prepared x 15) (k t : Nat) :
    Stamp.detector.fires (Lamp.trace x (erase k) t) ↔
      ∃n,t=541959*n ∧ lap k+13≤n := by
  rw [Register.detect (installed g)]
  simp only [drained]

theorem sampled (g : Prepared x 15) (k : Nat) :
    sent x (erase k) (lap k+5)=true ∧ delivered x (erase k) (lap k+5)=false := by
  rw [selected_value,physical g (allowed _),word,before_loss _ _ (by omega),
    (turning k 5).1,(turning k 5).2,erase,if_pos rfl]
  exact ⟨rfl,rfl⟩

/-- The entire counterfactual orbit departs from Rule 30 at one
specified cell and tick. -/
theorem single_change (g : Prepared x 15) (k t : Nat) (j : Int) :
    Lamp.trace x (erase k) (t+1) j≠Rule30.step (Lamp.trace x (erase k) t) j ↔
      t+1=loss k ∧ j=42512 := by
  rw [Lamp.transition]
  constructor
  · rintro ⟨n,r,h,p⟩
    have v : n=lap k+5 := by
      by_cases a : n=lap k+5
      · exact a
      rw [erase,if_neg a] at p
      contradiction
    exact ⟨by rwa [v] at r,h⟩
  rintro ⟨r,h⟩
  exact ⟨lap k+5,r,h,by rw [(sampled g k).1,erase,if_pos rfl];rfl⟩

theorem changed (g : Prepared x 15) (k : Nat) :
    inspect x Serial.quiet (lap k+6)=Tag.bits "0010110" ∧
    inspect x (erase k) (lap k+6)=Tag.bits "001" := by
  rw [inspect_eq g,inspect_eq g,word,word,recurrence,
    show lap k+6=lap k+5+1 by omega,path,
    show lap k+5+1=lap k+6 by omega,(turning _ _).1,(turning _ _).2]
  exact ⟨rfl,rfl⟩

end Rule30.TagRelay.Apex.Pin.Spool
