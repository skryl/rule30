import Rule30.QuickStopChimeEdit

/-! At the write date, all four assignments are tested on
each writer history. Every unsuccessful path enters the
all-time quiet set. Neither positive date is part of the row. -/
namespace Rule30.Quick.Stop.Free.Port.Chime
open Port.Queue (Safe Stable quiet)

def count : Bool → Digits → Nat
  | false,(false,false) => 51
  | false,(false,true) => 55
  | false,(true,false) => 59
  | false,(true,true) => 50
  | true,(true,true) => 54
  | true,_ => 53

def lock : Bool → Digits → Nat
  | false,(false,false) => 18
  | false,_ => 6
  | true,(false,false) => 3
  | true,_ => 8

def code (w : Bool) := if w then 125 else 39
def date (w : Bool) := if w then 736 else 692

variable (w : Bool) (q : Digits)

set_option maxRecDepth 8000
set_option maxHeartbeats 18000000

theorem checked :
    let z := middleWord w q
    let n := count w q
    clear z n=true ∧ (q≠both → Safe z n (lock w q)) ∧
      (q=both → sample (Port.raw z n)=code w) := by
  rcases q with ⟨a,b⟩
  cases w <;> cases a <;> cases b <;> decide +kernel

theorem idleStart : Safe (load false) 40 8 := by decide +kernel

theorem negative : Stable (start false) := quiet (ready false) (east _ _) idleStart

theorem cold (h : q≠both) : Stable (middle w q) :=
  quiet (joined w q).1 ((joined w q).2.1 _) ((checked w q).2.1 h)

theorem positive :
    First (issued (middle w both)) (count w both) ∧
    arrival (middle w both) (count w both)=date w-110 ∧
    operand (run (middle w both) (11*count w both))=code w := by
  have a := (joined w both).1
  have u := (joined w both).2.1
  have h := (checked w both).1
  have e := (checked w both).2.2 rfl
  have r := (a.prefix (w:=27) (u _) (by decide) h (Nat.le_refl _)).trans e
  refine ⟨a.positive (w:=27) (u _) (by decide) h (by rw [e];cases w <;> decide),?_,r⟩
  rw [arrival,choice,delay,r]
  cases w <;> decide

theorem veto (h : q≠both) (t : Nat) : history w q t 3=idle t := by
  by_cases l : t<110
  · exact (joined w q).2.2 _ l
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [future,cold w q h,idle,idle,show (110+u)%11=u%11 by omega]

theorem intact (t : Nat) (l : t<date w) : history w both t 3=idle t := by
  by_cases p : t<110
  · exact (joined w both).2.2 _ p
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
  have g := positive w
  rw [future,((joined w both).1.break_at g.1).1 _ (by rw [g.2.1];omega)]
  rw [idle,idle,show (110+u)%11=u%11 by omega]

theorem permanent (t : Nat) (l : date w≤t) :
    ∃ d,d<34 ∧ history w both (t+d) 3≠history w both (t+d+11) 3 := by
  have m : 110≤date w := by cases w <;> decide
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans m l)
  have g := positive w
  obtain ⟨d,a,b⟩ := ((joined w both).1.break_at g.1).2.2 u (by rw [g.2.1];omega)
  refine ⟨d,a,?_⟩
  rw [Nat.add_assoc 110 u d,Nat.add_assoc 110 (u+d) 11,future,future]
  exact b

theorem truth : history w q (date w) 3=decide (q=both) := by
  have d : idle (date w)=false := by cases w <;> decide
  by_cases h : q=both
  · subst q
    rw [decide_eq_true rfl]
    have g := positive w
    have e := (((joined w both).1.break_at g.1).2.1 (date w-110)).mpr g.2.1.symm
    have y := e.2.2.2.2.2
    rw [←future, Nat.add_sub_of_le (by cases w <;> decide : 110≤date w)] at y
    exact y
  rw [veto _ _ h,d,decide_eq_false h]

theorem decision : (∀ t,history w q t 3=idle t) ↔ q≠both := by
  refine ⟨?_,veto w q⟩
  intro h g
  have u := truth w q
  rw [h,decide_eq_true g] at u
  cases w <;> contradiction

end Rule30.Quick.Stop.Free.Port.Chime
