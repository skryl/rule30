import Rule30.DrainMachine

/-! A complete parity check and a complete timer pass leave
every data bit and the total clock budget untouched. -/
namespace Rule30.Drain
open Plan (Target)
variable (p : Target) (q : p.Phase)

theorem check (v : Tape) (r : Nat) :
    let u := (machine p).out (.check,q) r v
    bits u=bits v ∧ clocks u=clocks v ∧ active u=active v ∧
      marks u=(r%2+marks v)/2 := by
  induction v generalizing r with
  | nil => simp [Machine.out,bits,clocks,marks,active,sum] <;> omega
  | cons a v ih =>
    dsimp only
    rw [output]
    have f := ih (r+count Job.check a)
    dsimp only at f
    cases a with
    | bit b | clock b =>
      cases b <;>
        simp only [count,Token.alarm,Nat.add_zero] at f <;>
        simp only [count,emit,reduce,bits,clocks,marks,active,List.cons_append,List.nil_append,
          List.filterMap_cons,sum,Token.alarm,Token.budget,Token.active] at * <;>
        simp [f.1,f.2.1,f.2.2.1,f.2.2.2]
    | warn =>
      simp only [count,Token.alarm] at f
      simp only [count,emit,reduce,bits,clocks,marks,active] at *
      split <;> simp [f.1,f.2.1,f.2.2.1,f.2.2.2,sum,Token.alarm,Token.budget,Token.active] <;> omega

theorem timer (v : Tape) (r : Nat) :
    let u := (machine p).out (.timer,q) r v
    bits u=bits v ∧ clocks u=clocks v ∧ marks u=marks v ∧
      active u=(r%2+active v)/2 := by
  induction v generalizing r with
  | nil => simp [Machine.out,bits,clocks,marks,active,sum] <;> omega
  | cons a v ih =>
    dsimp only
    rw [output]
    have f := ih (r+count Job.timer a)
    dsimp only at f
    simp only [count,emit,bits,clocks,marks,active] at *
    cases a with
    | bit b | warn =>
      simp only [Token.active,Nat.add_zero] at f
      simp [half,sum,Token.alarm,Token.budget,Token.active,f.1,f.2.1,f.2.2.1,f.2.2.2]
    | clock b =>
      cases b with
      | false =>
        simp only [Token.active,Nat.add_zero] at f
        simp [half,sum,Token.alarm,Token.budget,Token.active,f.1,f.2.1,f.2.2.1,f.2.2.2]
      | true =>
        simp only [Token.active] at f
        by_cases e : r%2=1 <;>
          simp [half,e,sum,Token.alarm,Token.budget,Token.active,f.1,f.2.1,f.2.2.1,f.2.2.2] <;>
          omega

end Rule30.Drain
