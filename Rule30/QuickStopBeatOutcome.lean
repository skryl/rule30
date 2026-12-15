import Rule30.QuickStopBeatEdit

/-! The ordinary arrival cannot itself break the oscillator.
The terminal field must read exactly 100. Recovering that
field after an interrupted ordinary delivery recovers a break. -/
namespace Rule30.Quick.Stop.Free.Port.Beat
open Port.Queue (Safe Stable quiet)
open Mode

def date (w : Bool) := if w then 1022 else 923
def count (w : Bool) (q : Fin 8) :=
  if w then (if q=1 then 76 else if q=6 then 66 else 75)
  else if q=1 then 67 else 65
def lock (w : Bool) (q : Fin 8) := if w then (if q=6 then 18 else 26) else 8

variable (w : Bool) (q : Fin 8)

set_option maxRecDepth 11000
set_option maxHeartbeats 36000000

theorem checked :
    let z := cap w q
    let n := count w q
    clear z n=true ∧ (q≠1 → Safe z n (lock w q)) ∧
      (q=1 → sample (Port.raw z n)=125) := by
  cases w <;> revert q <;> decide +kernel

theorem cold (h : q≠1) : Stable (terminal w q) :=
  quiet (arrived w q).1 ((arrived w q).2.1 _) ((checked w q).2.1 h)

theorem positive :
    First (issued (terminal w 1)) (count w 1) ∧
    arrival (terminal w 1) (count w 1)=date w-154 ∧
    operand (run (terminal w 1) (11*count w 1))=125 := by
  have a := (arrived w 1).1
  have u := (arrived w 1).2.1
  have h := (checked w 1).1
  have e := (checked w 1).2.2 rfl
  have r := (a.prefix (w:=27) (u _) (by decide) h (Nat.le_refl _)).trans e
  refine ⟨a.positive (w:=27) (u _) (by decide) h (by rw [e];decide),?_,r⟩
  rw [arrival,choice,delay,r]
  cases w <;> decide

theorem veto (h : q≠1) (t : Nat) : history w q t 3=idle t := by
  by_cases l : t<154
  · exact (arrived w q).2.2 _ l
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [future,cold w q h,idle,idle,show (154+u)%11=u%11 by omega]

theorem intact (t : Nat) (l : t<date w) : history w 1 t 3=idle t := by
  by_cases p : t<154
  · exact (arrived w 1).2.2 _ p
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
  have g := positive w
  rw [future,((arrived w 1).1.break_at g.1).1 _ (by rw [g.2.1];omega)]
  rw [idle,idle,show (154+u)%11=u%11 by omega]

theorem permanent (t : Nat) (l : date w≤t) :
    ∃ d,d<34 ∧ history w 1 (t+d) 3≠history w 1 (t+d+11) 3 := by
  have m : 154≤date w := by cases w <;> decide
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans m l)
  have g := positive w
  obtain ⟨d,a,b⟩ := ((arrived w 1).1.break_at g.1).2.2 u (by rw [g.2.1];omega)
  refine ⟨d,a,?_⟩
  rw [Nat.add_assoc 154 u d,Nat.add_assoc 154 (u+d) 11,future,future]
  exact b

theorem truth : history w q (date w) 3=decide (q=1) := by
  have d : idle (date w)=false := by cases w <;> decide
  by_cases h : q=1
  · subst q
    rw [decide_eq_true rfl]
    have g := positive w
    have e := (((arrived w 1).1.break_at g.1).2.1 (date w-154)).mpr g.2.1.symm
    have y := e.2.2.2.2.2
    rw [←future,Nat.add_sub_of_le (by cases w <;> decide : 154≤date w)] at y
    exact y
  rw [veto _ _ h,d,decide_eq_false h]

theorem decision : (∀ t,history w q t 3=idle t) ↔ q≠1 := by
  refine ⟨?_,veto w q⟩
  intro h g
  have u := truth w q
  rw [h,decide_eq_true g] at u
  cases w <;> contradiction

theorem port :
    let h := history w 1
    Look.flag (terminal w 1) (date w-197) ∧
    Look.sign (h (date w-43))=true ∧ operand (h (date w-32))=125 ∧
    ∀ r : Fin 8,run (Look.put (h (date w-43)) r) 43 3=decide (r.val=4) := by
  have g := positive w
  have a := (arrived w 1).1
  have v : 230≤date w := by cases w <;> decide
  have e : Look.flag (terminal w 1) (date w-197) := by
    rw [Look.alarm a,(a.break_at g.1).2.1,g.2.1]
    omega
  dsimp only
  rw [show date w-32=154+11*count w 1 by cases w <;> decide,
      show date w-43=154+(date w-197) by cases w <;> decide,future,future]
  exact ⟨e,e.2,g.2.2,Look.truth a e⟩

end Rule30.Quick.Stop.Free.Port.Beat
