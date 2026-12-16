import Rule30.PentaTollSwiftPanel

/-! Every Triad instruction has one of the certified shapes,
including the conditional restorations and halt labels. -/
namespace Rule30.Penta.Toll.Swift
open Triad (Token encoded)
set_option Elab.async false
variable {Q : Type}

private def Simple (a : Token Q) (w : Counter.Rule Q) :=
  Shape a false (encoded (w.output false)) (encoded (w.output true))

private theorem increase (a : Token Q) (i : Q) (r : Bool) (c : Counter.Cell) :
    Simple a (Counter.increase i r c) := by
  cases c with
  | value b d =>
    cases b <;> cases d <;> first | exact Shape.one _ _ | exact Shape.three _ _ _
  | _ => exact Shape.one _ _

private theorem test (a : Token Q) (i : Q) (r : Bool) (c : Counter.Cell) :
    Simple a (Counter.test i r c) := by
  cases c with
  | value b d => cases d <;> first | exact Shape.one _ _ | exact Shape.skip
  | mid => exact Shape.one _ _
  | _ => exact Shape.high _

private theorem first (a : Token Q) (i : Q) (r : Bool) (c : Counter.Cell) (w : Two.Instr Q) :
    Simple a (Counter.first i r c w) := by
  cases w with
  | halt => exact Shape.skip
  | incX j => cases r <;> first | exact increase a j _ c | exact Shape.one _ _
  | incY j => cases r <;> first | exact increase a j _ c | exact Shape.one _ _
  | decX => cases r <;> first | exact test a i _ c | exact Shape.one _ _
  | decY => cases r <;> first | exact test a i _ c | exact Shape.one _ _

variable (p : Counter.Program Q) (v : Token Q)

theorem style : Shape v (Triad.alert p v) (Triad.emit p false v) (Triad.emit p true v) := by
  cases v with
  | base a =>
    cases a with
    | current i r c =>
      rw [Triad.emit,Triad.emit]
      cases h : Triad.alert p (.base (.current i r c))
      · exact first (.base (.current i r c)) i r c (p i)
      exact .stop
    | _ => exact .one _ _
  | relay a => exact .one _ _
  | clear a => cases a <;> first | exact Shape.one _ _ | exact Shape.three _ _ _

def panel := select v (Triad.alert p v) (Triad.emit p false v) (Triad.emit p true v)
def rule : Rule := ⟨(panel p v).mode,Triad.toggle p v,true⟩

theorem sign : ((rule p v).act==.stop)=Triad.alert p v := (style p v).mark

theorem outputs (q b : Bool) : Pitch.strip ((panel p v).list (q,b))=
    Pitch.emit p q (if b then some v else none) := by
  rw [panel,(style p v).labels]
  cases b <;> cases q <;> rfl

end Rule30.Penta.Toll.Swift
