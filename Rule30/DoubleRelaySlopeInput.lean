import Rule30.DoubleRelaySlopeSimulation

/-!
The input compiler and the fixed alarms are unchanged. Both live
rates are available on the very same lower-bank representation.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Slope
open Fixed (Bits)
open Wire (site)

theorem binary (xs ys : Bits) :
    let m := Pair.digits xs ys
    let x := Pair.encoder.row (Pair.pack xs ys)
    let t := Pair.time xs ys
    let r := Pair.answerBit xs ys
    let s := site m m
    let z := entry (value xs) (value ys)
    Wire.East x (s+1) ∧ x s=false ∧
    sim.Rel z x ∧
    (∃ rs : List Item, Observed x s (Pair.total xs ys) rs ∧ Run z rs (finish r)) ∧
    (Halts (Two.step code) (Two.stopped code) z ↔ Window.alarm.eventually x) ∧
    (Window.alarm.eventually x ↔ Rotor.Front.Pair.Compass.Queue.Flare.Column.detects x) ∧
    (Rotor.Front.Pair.Compass.Queue.Flare.Column.detects x ↔ r=true) ∧
    Window.Report x r t ∧ Window.Rhythm x r 0 (t+1) := by
  have a := Pair.ready xs ys
  have d : (Pair.payload xs ys).length=Pair.digits xs ys :=
    Pair.exactSize xs (Pair.high ys) (Pair.nextBit ys) (Pair.bit ys)
  have u : Wire.flow (Pair.payload xs ys) false=Pair.answerBit xs ys := by
    rw [Pair.payload,Pair.outcome (Pair.canonical ys),Pair.fields];rfl
  obtain ⟨rs,f,g⟩ := complete (xs:=xs) (b:=Pair.nextBit ys) (l:=Pair.bit ys) (Pair.canonical ys) a
  rw [Pair.fields] at g
  have z := f.live a d rfl u g
  rw [←show Pair.payload xs ys=Pair.deck xs (Pair.high ys) (Pair.nextBit ys) (Pair.bit ys) from rfl,d] at f
  have v := Pair.binary xs ys
  dsimp only at v ⊢
  rw [Pair.row] at v ⊢
  exact ⟨v.1,v.2.1,z,⟨rs,f,g⟩,sim.correct z,v.2.2.2.2.2⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Slope
