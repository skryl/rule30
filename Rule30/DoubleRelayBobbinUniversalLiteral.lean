import Rule30.DoubleRelayBobbinUniversalPrior

/-! Exact ordinary instruction count on the smallest halt table.
Only a 25-order prefix is evaluated directly. The final order and
the absence of all earlier halts follow from general trajectory lemmas. -/
namespace Rule30.DoubleRelay.Bobbin.Universal
open Two
set_option Elab.async false

def tiny : Fin 1 → Instr (Fin 1) := fun _ => .halt
def exampleStart := initial tiny ⟨0,0,0⟩
def exampleEnd := Quotient.initial alphabet interpreter (.stop,22235661)
def exampleTime : Nat := 29768009946

theorem exampleInput :
    exampleStart.pc.val=3 ∧ exampleStart.x=823543 ∧ exampleStart.y=0 := by
  decide +kernel

theorem exampleOutput :
    exampleEnd.pc.val=173 ∧ exampleEnd.x=22235661 ∧ exampleEnd.y=0 := by
  decide +kernel

private def beginAt : World := (.copy,823543)
private def lastAt : World := (.back .op0 true,22235661)
private def lastOrder : Quotient.Order Stage := ⟨4,2,.back .op0 true,.stop⟩

private theorem order_prefix :
    Quotient.clock interpreter beginAt 25=29714644358 ∧
    iterateSource (Quotient.next interpreter) beginAt 25=lastAt := by
  decide +kernel

private theorem compiled_prefix :
    iterateSource (Two.step program) exampleStart 29714644358 =
      Quotient.initial alphabet interpreter lastAt := by
  have h := Quotient.compiled alphabet interpreter beginAt 25
  rw [order_prefix.1,order_prefix.2] at h
  exact h

theorem exampleExit :
    iterateSource (Two.step program) exampleStart exampleTime = exampleEnd := by
  rw [show exampleTime=29714644358+Quotient.cost interpreter lastAt from
    by decide +kernel,Quotient.compose,compiled_prefix,program,Quotient.command]
  have h : Quotient.next interpreter lastAt = (.stop,22235661) := by decide +kernel
  rw [h]
  rfl

theorem examplePrior :
    ¬ stopped program (iterateSource (Two.step program) exampleStart (exampleTime-1)) := by
  rw [show exampleTime-1=29714644358+(lastOrder.cost 22235661-1) from
    by decide +kernel,Quotient.compose,compiled_prefix]
  exact priorCompiled alphabet
    (show interpreter (.back .op0 true)=some lastOrder from rfl) 22235661

theorem exampleExact (n : Nat) :
    stopped program (iterateSource (Two.step program) exampleStart n) ↔ exampleTime ≤ n := by
  constructor
  · intro h
    by_cases a : exampleTime≤n
    · exact a
    apply False.elim
    apply examplePrior
    rw [show exampleTime-1=n+(exampleTime-1-n) by omega,Quotient.compose,Two.fixed h]
    exact h
  intro l
  have g : stopped program exampleEnd := (status (.stop,22235661)).mpr rfl
  rw [←Nat.add_sub_of_le l,Quotient.compose,exampleExit,Two.fixed g]
  exact g

end Rule30.DoubleRelay.Bobbin.Universal
