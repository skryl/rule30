import Rule30.DoubleRelayPulseSerialFields

/-! The same serial measurement stream recovers full source reports for
either the 32-label program or the 40-label variable-rate program. -/
namespace Rule30.Two.Feedback.Five.Watch.Wire.Pulse.Serial
open Rotor.Front Ruler Routing.Op
open OutPort (Digit Armed)
set_option Elab.async false

def pairedEmit (z : Bool) (r : Fold.Frame.Role) (q : Bool) :=
  if z then (Fold.Pair.task r).emit q else (r.token.emit q).map Fold.Pair.item
def rateEmit (z : Bool) (r : Fold.Frame.Role) (q : Bool) :=
  if z then Fold.Slope.taskReports (Fold.Pair.task r) q else Fold.Slope.group r q

variable {n m : Nat} {s : Int} {x : Row} {q : Bool} {ds : Tape}

theorem labels {rs : List Fold.Pair.Item} (w : Fold.Pair.Observed x s n rs)
    (h : At m x ds q) (p : Layout ds n) (d : s=site m ds.length) :
    tally pairedEmit (log ds q)=rs := by
  induction w generalizing ds q with
  | done _ =>
    subst d
    obtain ⟨ys,b,l,_,_,e⟩ := p.split h
    rw [e pairedEmit]
    cases l
    rw [log,show ∀ {α : Type} (f : Bool → Fold.Frame.Role → Bool → List α),tally f []=[] from fun _ => rfl,List.append_nil]
    rfl
  | step _ _ ih =>
    subst d
    obtain ⟨ys,b,l,a,o,e⟩ := p.split h
    rw [e pairedEmit,ih a l o.symm]
    rfl

theorem rates {rs : List Fold.Slope.Item} (w : Fold.Slope.Observed x s n rs)
    (h : At m x ds q) (p : Layout ds n) (d : s=site m ds.length) :
    tally rateEmit (log ds q)=rs := by
  induction w generalizing ds q with
  | done _ =>
    subst d
    obtain ⟨ys,b,l,_,_,e⟩ := p.split h
    rw [e rateEmit]
    cases l
    rw [log,show ∀ {α : Type} (f : Bool → Fold.Frame.Role → Bool → List α),tally f []=[] from fun _ => rfl,List.append_nil]
    rfl
  | step _ _ ih =>
    subst d
    obtain ⟨ys,b,l,a,o,e⟩ := p.split h
    rw [e rateEmit,ih a l o.symm]
    rfl


open Fold.Fixed (Bits)

theorem both (xs ys : Bits) :
    let x := Fold.Pair.encoder.row (Fold.Pair.pack xs ys)
    let r := Fold.Pair.answerBit xs ys
    let a := Watch.value xs
    let b := Watch.value ys
    ∃ s t es, East x (s+1) ∧ Read (movie x) s t es r ∧
      Fold.Pair.Run (Fold.Pair.entry a b) (tally pairedEmit es) (Fold.Pair.finish r) ∧
      Fold.Slope.Run (Fold.Slope.entry a b) (tally rateEmit es) (Fold.Slope.finish r) := by
  have p := Fold.Pair.binary xs ys
  have f := Fold.Slope.binary xs ys
  dsimp only at p f ⊢
  rw [Fold.Pair.row] at p f ⊢
  have d : (Fold.Pair.payload xs ys).length=Fold.Pair.digits xs ys :=
    Fold.Pair.exactSize xs (Fold.Pair.high ys) (Fold.Pair.nextBit ys) (Fold.Pair.bit ys)
  have u : flow (Fold.Pair.payload xs ys) false=Fold.Pair.answerBit xs ys := by
    rw [Fold.Pair.payload,Fold.Pair.outcome (Fold.Pair.canonical ys),Fold.Pair.fields];rfl
  have a := Fold.Pair.ready xs ys
  have g := read a
  rw [d,u] at g
  obtain ⟨rs,w,b⟩ := p.2.2.2.1
  obtain ⟨vs,h,c⟩ := f.2.2.2.1
  refine ⟨_,_,_,p.1,g,?_⟩
  rw [labels w a (paired xs ys) (by rw [d]),rates h a (paired xs ys) (by rw [d])]
  exact ⟨b,c⟩

end Rule30.Two.Feedback.Five.Watch.Wire.Pulse.Serial
