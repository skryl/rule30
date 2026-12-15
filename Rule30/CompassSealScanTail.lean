import Rule30.CompassSentinelSchedule

/-!
Reading the terminal payload one low bit at a time. The
reader keeps a carry between zero and forty. A second position
reads one zero digit of the original address per output bit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.SealScan

open Pulse (Word)
open Plan (Target)
open Bell (unit)
open Seal (payload)

def tail (p : Target) (u : Word) := Bell.terminal (payload p u)

def fee (b : Bool) := if b then 40 else 14

def bit (c : Fin 41) (x : Nat) := decide (x%4=c.val%4)

def carry (c : Fin 41) (b : Bool) : Fin 41 :=
  ⟨(c.val+fee b)/2,by cases b <;> simp [fee] <;> omega⟩

variable (p : Target) (u : Word)

theorem even : tail p u%2=0 := by
  unfold tail Bell.terminal;omega

theorem cons (b : Bool) :
    tail p (b::u)=2*tail p u+fee b := by
  cases b <;> simp [tail,payload,fee,Bell.terminal,Bell.number] <;> omega

theorem little (c : Fin 41) (b : Bool) :
    bit c (tail p (b::u)+c.val)=b := by
  have := even p u
  rw [cons]
  cases b <;> simp [bit,fee] <;> omega

theorem next (c : Fin 41) (b : Bool) (x : Nat) (g : x%2=c.val%2) :
    x/2=tail p u+(carry c b).val ↔ x=tail p (b::u)+c.val := by
  rw [cons]
  cases b <;> simp [carry,fee] <;> omega

def history (c : Fin 41) (m x : Nat) : Option Word :=
  if m%2=1 then
    if x=tail p []+c.val then some [] else none
  else
    if m=0 ∨ m%64≠0 ∨ x%2≠c.val%2 then none
    else
      let b := bit c x
      List.cons b <$> history (carry c b) (m/64) (x/2)
termination_by m
decreasing_by omega


theorem shift (j d : Nat) : unit (j+1)*d=64*(unit j*d) := by
  rw [Bell.stepUnit,Nat.mul_comm (unit j),Nat.mul_assoc]

theorem pushed (x : Option Word) (a b : Bool) :
    (List.cons a <$> x)=some (b::u) ↔ a=b ∧ x=some u := by
  cases x <;> simp

theorem extracted (j d : Nat) (h : d%2=1) (c : Fin 41) (x : Nat) :
    history p c (unit j*d) x=some u ↔ u.length=j ∧ x=tail p u+c.val := by
  induction j generalizing u c x with
  | zero =>
    rw [history,show unit 0*d=d by simp [unit],if_pos h]
    cases u <;> simp
  | succ j ih =>
    have a := Nat.mul_pos (Bell.positive j) (show 0<d by omega)
    rw [history,shift,if_neg (by omega),Nat.mul_div_cancel_left _ (by decide)]
    by_cases e : x%2=c.val%2
    · rw [if_neg (by omega)]
      cases u with
      | nil => simp
      | cons b u =>
        dsimp only
        rw [pushed,ih,List.length_cons,Nat.succ.injEq,next _ _ _ _ _ e]
        constructor
        · rintro ⟨rfl,h⟩;exact h
        rintro ⟨g,rfl⟩
        rw [little]
        exact ⟨rfl,g,rfl⟩
    rw [if_pos (by omega)]
    have := even p u
    simp;omega

end Rule30.Rotor.Front.Pair.Compass.SealScan
