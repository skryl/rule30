import Rule30.TwoCM
import Rule30.PentaVisits

/-! The fixed five-phase source accepts an arbitrary CM2 instance.
Its Rule 30 realization here is limited to externally scheduled samples. -/
namespace Rule30.Penta.CM
set_option Elab.async false
variable (p : Two.CM.Table) (s : Two.CM.State)

def input := Fixed.input (Two.CM.program p) (Two.CM.start p s)

theorem source :
    Halts CTS.next CTS.halted (CTS.initial Fixed.source (input p s)) ↔
      Halts (Two.CM.next p) (Two.CM.finished p) s :=
  (Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans (Two.CM.correct p s)

theorem observation :
    Observer.permanent Fixed.source Fixed.source (input p s) ↔
      Halts (Two.CM.next p) (Two.CM.finished p) s :=
  (Observer.permanent_iff ..).trans (source p s)

theorem retry (service : Nat → Prop) (live : ∀i,∃m,i≤m ∧ service m)
    (rounds : Nat → Nat) (cut : Nat) :
    (∃m,cut≤m ∧ service m ∧
        Observer.alarm Fixed.source Fixed.source (input p s) m (rounds m)=true) ↔
          Halts (Two.CM.next p) (Two.CM.finished p) s :=
  (Observer.cofinal _ _ _ service live rounds cut).trans (source p s)

theorem terminates :
    Halts CTS.next CTS.halted (CTS.initial Fixed.source (input p s)) ↔
      Two.CM.Terminates p s :=
  (source ..).trans (Two.CM.partialRun ..)

theorem example3 (x y : Nat) :
    Observer.permanent Fixed.source Fixed.source (input Two.CM.example3 ⟨0,x,y⟩) ↔ 0<x :=
  (observation ..).trans ((Two.CM.partialRun ..).trans (Two.CM.example3_result x y))

end Rule30.Penta.CM
