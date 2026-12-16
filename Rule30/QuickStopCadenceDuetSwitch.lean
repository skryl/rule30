import Rule30.QuickStopCadenceDuetVertical

/-! The same pin at every command can switch to the entire eastern history of the zero branch. A second change one command later restores the live suffix. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Duet

open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open Rotor.Front.Pair.Compass.Queue.Flare (Copy.flip)
open Watched.Control.Motion.Vault.Ray (walk)
open Duplex (shifted)

def base := board false true
def site (k : Nat) : Int := 44+↑(11*k:Nat)
def code (k : Nat) (b : Bool) : Nat :=
  if k%2=0 then (if b then 43 else 41) else (if b then 52 else 54)
def stateAt (k : Nat) (b : Bool) := if k%2=0 then start false b else singleton b
def mask (k : Nat) := 2^(44+11*k)
def toggle (k : Nat) (x : Row) := Chime.modify x (mask k)
def switched (k : Nat) := toggle k (run base (11*k))
def restored (n : Nat) := toggle (2*n+1) (run (switched (2*n)) 11)

variable {x : Row} {k n : Nat} {b : Bool}

theorem shape (h : Top x (site k) (code k b)) : Rel x (site k) (stateAt k b) := by
  let r : Node := if k%2=0 then if b then 3 else 0 else if b then 4 else 1
  have t : tag r=code k b := by
    unfold code r
    split <;> cases b <;> decide
  refine ⟨r,t.symm ▸ h,eq_cfg ?_⟩
  unfold stateAt r
  split <;> cases b <;> decide +kernel

theorem flip (x : Row) (k : Nat) : toggle k x=Copy.flip x (site k+1) := by
  rw [toggle,mask,Chime.change,show (1:Int)+↑(44+11*k:Nat)=site k+1 by unfold site;omega]

theorem only (x : Row) (k : Nat) (i : Int) :
    toggle k x i≠x i ↔ i=site k+1 := by
  rw [flip]
  by_cases h : i=site k+1
  · subst i;simp [Copy.flip]
  simp [Copy.flip,h,Ne.symm h]

theorem turn (h : Top x (site k) (code k b)) :
    Top (toggle k x) (site k) (code k (!b)) := by
  have e : code k (!b)=code k b ^^^ 2^1 := by
    unfold code
    split <;> cases b <;> decide
  intro i
  rw [flip,Copy.flip,h i,e,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases a : i=1
  · subst i;simp
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]

theorem forward (h : Top x (site k) (code k b)) (l : k%2=0 ∨ b=true) :
    Top (run x 11) (site (k+1)) (code (k+1) b) := by
  have v := shifted h 11
  rw [show site k+↑(11:Nat)=site (k+1) by unfold site;omega] at v
  have w : walk (code k b) 11=code (k+1) b := by
    unfold code
    by_cases e : k%2=0
    · rw [if_pos e,if_neg (show (k+1)%2≠0 by omega)]
      cases b <;> decide +kernel
    rw [if_neg e,if_pos (show (k+1)%2=0 by omega),l.resolve_left e]
    decide +kernel
  rwa [w] at v

theorem repeated (k : Nat) : Top (run base (11*k)) (site k) (code k true) := by
  induction k with
  | zero => exact upper false true
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact forward ih (Or.inr rfl)

theorem altered (k : Nat) : Top (switched k) (site k) (code k false) := turn (repeated k)

theorem repaired (n : Nat) :
    Top (restored n) (site (2*n+1)) (code (2*n+1) true) :=
  turn (forward (altered (2*n)) (Or.inl (by omega)))

theorem translated (k t i : Nat) :
    run (switched k) t (site k+↑t+↑i)=
    run (board false false) (11*(k%2)+t) (site (k%2)+↑t+↑i) := by
  have v := shifted (upper false false) (11*(k%2))
  have e : walk (label false false) (11*(k%2))=code k false := by
    unfold code
    rcases (show k%2=0 ∨ k%2=1 by omega) with l|l <;> rw [l] <;> decide +kernel
  rw [e] at v
  rw [run_add,shifted (altered k) t i]
  exact (shifted v t i).symm

theorem merged (n t i : Nat) :
    run (restored n) t (site (2*n+1)+↑t+↑i)=
    run base (11*(2*n+1)+t) (site (2*n+1)+↑t+↑i) := by
  rw [run_add,shifted (repaired n) t i,shifted (repeated (2*n+1)) t i]

theorem drain (k : Nat) :
    let t := 2-k%2
    before (stateAt k false) t ∧
    CTS.halted (iterateSource CTS.next (stateAt k false) t) ∧
    tape (read (run (switched k) (11*t)) (site k+↑(11*t:Nat)))=[] := by
  have v : before (stateAt k false) (2-k%2) ∧
      CTS.halted (iterateSource CTS.next (stateAt k false) (2-k%2)) := by
    unfold stateAt
    rcases (show k%2=0 ∨ k%2=1 by omega) with l|l <;> rw [l]
    · refine ⟨?_,rfl⟩
      intro j e
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> exact fun h => List.cons_ne_nil _ _ h
    refine ⟨?_,rfl⟩
    intro j e
    rw [show j=0 by omega]
    exact fun h => List.cons_ne_nil _ _ h
  have u := ((shape (altered k)).visit v.1).readout
  exact ⟨v.1,v.2,congrArg CTS.Config.tape u |>.trans v.2⟩

end Rule30.Quick.Stop.Free.Port.Cadence.Duet
