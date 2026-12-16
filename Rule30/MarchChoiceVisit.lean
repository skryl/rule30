import Rule30.MarchChoiceChild

namespace Rule30.MovingReel.March.Choice
open Mask (Gates plan)
open Log (Tape)
open Tap (ask drive)
open Toggle (frame boot)
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option Elab.async false

variable {n k j : Nat} {a b q : Bool}

open Rule30.Penta.Counter (Program)
open Rule30.Penta.Triad (Token toggle emit alert)
variable {Q : Type}

variable (p : Program Q) (r : Nat → Probe Q) (w : Nat) (u : Nat → Slot Q) (q : Bool)

def visit (p : Program Q) (r : Nat → Probe Q) (w : Nat) (u : Nat → Slot Q) : Script :=
  fun k=>
    let j := k/(w+1)
    let i := k%(w+1)
    if i<w then inspect p (u j) (r i) else finish p (u j)

def start (w j : Nat) := (w+1)*j

theorem cut (j i : Nat) (l : i≤w) :
    (start w j+i)/(w+1)=j ∧ (start w j+i)%(w+1)=i := by
  rw [start,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (show i<w+1 by omega),Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show i<w+1 by omega)]
  exact ⟨rfl,rfl⟩

theorem atData (l : k<w) (j : Nat) :
    visit p r w u (start w j+k)=inspect p (u j) (r k) := by
  have e := cut w j k (by omega)
  simp only [visit,e.1,e.2,if_pos l]

theorem atEnd (j : Nat) :
    visit p r w u (start w j+w)=finish p (u j) := by
  have e := cut w j w (by omega)
  simp [visit,e.1,e.2]

def status (p : Program Q) (u : Nat → Slot Q) (q : Bool) : Nat → Bool
  | 0 => q
  | i+1 => status p u q i ^^ delta p (u i)

theorem held (j : Nat) (l : k≤w) :
    carry (visit p r w u) q (start w j+k)=carry (visit p r w u) q (start w j) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [←Nat.add_assoc,carry,atData p r w u (by omega),ih (by omega)]
    exact (check _ _ _ _).2

theorem bridge (j : Nat) :
    carry (visit p r w u) q (start w j)=status p u q j := by
  induction j with
  | zero => rw [start,Nat.mul_zero];rfl
  | succ j ih =>
    rw [show start w (j+1)=start w j+w+1 by unfold start;rw [Nat.mul_succ];omega,
      carry,atEnd,held p r w u q j (by omega),ih,status]
    exact (complete _ _ _).2

end Rule30.MovingReel.March.Choice
