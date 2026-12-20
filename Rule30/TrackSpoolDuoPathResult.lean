import Rule30.TrackSpoolDuoPathRun

/-! Two arbitrary successive instructions, including consecutive
decrements on the same or different registers. Actual raw outputs
are compared to full cyclic-tag states. The costs describe the
comparison and are not used to schedule the displays. -/
namespace Rule30.TrackSpool.Duo.Twins.Path
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
set_option Elab.async false
set_option maxHeartbeats 450000

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))
  {u v : Twin.Bank} {x : Row} {z : Int}

def Result (q : Fin n) (u v : Twin.Bank) (x : Row) (z : Int) :=
  let P := Twin.payload p
  let c := Twin.controller p
  let t := Two.step p s
  let r := Two.step p t
  let w := Twin.load q u v
  let w₁ := Twin.advance p w
  let w₂ := Twin.advance p w₁
  let v₀ := layout q u v
  let v₁ := operation p q (tested p s) v₀
  let a := price p q v₀
  let b := price p t.pc v₁
  let f := observe p q x z (symbols q u v).length u.length
  let y := Switch.source P (f 0)
  f 0=(Twin.symbols n).input c w ∧
  iterateSource CTS.next y a=Switch.source P (f 1) ∧
  iterateSource CTS.next y (a+b)=Switch.source P (f 2) ∧
  Forecast.Front (Twin.symbols n) c w₁ (f 1) ∧
  Forecast.Front (Twin.symbols n) c w₂ (f 2) ∧
  Twin.Holds t w₁ ∧ Twin.Holds r w₂ ∧
  Twin.read w₁=some t ∧ Twin.read w₂=some r ∧
  w₁.length=w.length+Twin.Live.delta p s ∧
  w₂.length=w₁.length+Twin.Live.delta p t

theorem result (d : Ready p s.pc x z (symbols s.pc u v)) (a : Twin.Fit s u)
    (b : Twin.Fit s v) (l : ¬Two.stopped p s) (h : ¬Two.stopped p (Two.step p s)) :
    Result p s s.pc u v x z := by
  have g := loaded p s a b
  obtain ⟨e,j⟩ := execute p s g l
  obtain ⟨f,k⟩ := execute p _ e h
  dsimp only [Result]
  rw [start d,first d a l h,second d a l h]
  refine ⟨?_,j,?_,e.2.2.2,f.2.2.2,e.1,f.1,Twin.decode e.1,Twin.decode f.1,
    Twin.Live.growth _ _ _ g.1 l,Twin.Live.growth _ _ _ e.1 h⟩
  · rw [word,flatten _ _ (nonempty s a)]
    rfl
  simp only [config] at j k
  rw [Code.plus,j,k]

theorem installed (z : Int) (a : Twin.Fit s u) (b : Twin.Fit s v)
    (l : ¬Two.stopped p s) (h : ¬Two.stopped p (Two.step p s)) :
    Result p s s.pc u v (board p s.pc z (symbols s.pc u v)) z :=
  result p s (standalone _ _ _ _) a b l h

end Rule30.TrackSpool.Duo.Twins.Path
