import Rule30.QuickStopChordData

/-! Two baselines. After a long, irregular sequence of failed
operands both orbits enter a proven invariant. The result survives
arbitrary changes above the finite installation. -/
namespace Rule30.Quick.Stop.Free.Port.Chord
set_option maxRecDepth 6000
set_option exponentiation.threshold 16384

def width (b : Bool) := 35+11*settle b
def On (b : Bool) (x : Row) := Primed x ∧ Upper x (width b) (plain b)

theorem baseline (b : Bool) : On b (seedRow (plain b)) :=
  ⟨init (by cases b <;> decide +kernel),east _ _⟩

variable {x : Row} {b : Bool} (g : On b x)
include g

theorem protectedEnd : Neutral (run x (11*settle b)) := by
  obtain ⟨a,v,_⟩ := g.1.path (w:=35) g.2 (by decide) (settleProof b).1
  have i : label b<(state false).size := by cases b <;> decide
  exact a.neutral (i:=⟨_,i⟩) v (settleProof b).2

theorem always (t : Nat) : run x t 3=idle t := by
  by_cases a : t<11*settle b
  · exact g.1.running (g.1.path (w:=35) g.2 (by decide) (settleProof b).1).2.2 a
  have z := (protectedEnd g).running.1 (t-11*settle b)
  rw [←run_add,show 11*settle b+(t-11*settle b)=t by omega,idle,
    show (t-11*settle b)%11=t%11 by omega] at z
  exact z

theorem never (t : Nat) : ¬reports x t := by
  have c : cyclic x := by intro u;rw [always g,always g,period]
  intro a
  have m : ∃j,trial x j=true :=
    g.1.armed.exact_stop.2.2.1.mp ⟨t,a⟩
  exact g.1.armed.exact_stop.2.1.mpr m c

theorem lateOperand (i : Nat) : operand (run x (11*(settle b+i)))=
    if i%2=0 then operand (run x (11*settle b))
    else 121-operand (run x (11*settle b)) := by
  rw [Nat.mul_add,run_add]
  have f := protectedEnd g
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,run_add,(f.returned i).toggle.2,ih]
    by_cases h : i%2=0
    · rw [if_pos h,if_neg (by omega)]
    rw [if_neg h,if_pos (by omega)]
    rcases f.toggle.1 with e|e <;> rw [e] <;> decide

end Rule30.Quick.Stop.Free.Port.Chord
