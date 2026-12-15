import Rule30.CompassBellApertureSevenSoundParityWords

/-! One master clock and one geometry per data length and
expansion depth. Every bit participates in the generated parity.
Alarms trigger on the same two sites at all lengths and depths. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Balance
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry
open SparseTag (Bits)

theorem family (d L : Nat) (w : Bits) (l : w.length=L) :
    let v := raw d w
    let c := clock v
    let k := index d L
    let x := code.row v
    let b := Canal.Latch.Parity.parity w
    v.length=4^d*(16*L+12) ∧ visits v=k ∧
      (code.data v).length=widthAt k ∧ c.x=x ∧
      c.P=2^11*6929 ∧ c.E=entry v ∧ c.Loaded program ∧
      c.tap (site k)=origin k ∧
      (∀t,∀i≥origin k,Ruler.frame x t i=
        Ruler.frame ((master k).row (entry v)) t (i+displacement k)) ∧
      (∀i<k,¬c.RawReport (Fast.shape program) 0 i 0) ∧
      (c.RawReport (Fast.shape program) 0 k 0 ↔ b=true) ∧
      c.State (CTS.initial program [b]) (age v) ∧
      start v k=time v ∧ run x (time v) (origin k+↑(time v))=b ∧
      (Two.alarm.eventually x ↔ b=true) := by
  subst L
  have h := valid d w
  have z := h.generated
  have g := h.signal.2
  rw [←position,h.fixed] at g
  dsimp only
  rw [←constant,show (raw d w).length=4^d*(16*w.length+12) by
    rw [raw,Canal.Latch.Parity.Layers.width,width]]
  exact ⟨rfl,rfl,h.footprint,(timing _).2.2.trans (encoded _).symm,
    (timing _).1.trans pace,(timing _).2.1,loaded _,h.fixed,
    by rw [encoded];exact h.above,z.1,z.2.1,z.2.2.1,h.atEnd,g,
    h.heard.1.trans h.decision⟩

theorem positiveRun (d : Nat) (w : Bits) (e : Canal.Latch.Parity.parity w=true) :
    let v := raw d w
    let x := code.row v
    let c := clock v
    let j := site (visits v)
    let u := time v
    let y := Canal.Fork.cut c j u
    c.Mark 4 0 (c.row (age v)) ∧ c.tap j+↑u=pin v ∧ run x u (pin v)=true ∧
    (∀i,y i≠run x u i ↔ i=pin v) ∧
    ¬c.Mark 4 0 (Canal.Fork.viewed c j u 0) ∧
    ∀m,let F := first v+1677*m
       Break (view x m) F ∧ Two.Both (view x m) (F+98) ∧
       (4*m≤u → u<F ∧ F+98<start v (visits v+1)) ∧
       Landing.InPhase (view y m) u ∧ Two.QuietBoth (view y m) u ∧
       ¬alarmBit.eventually (view y m) := by
  have h := valid d w
  rw [e] at h
  refine ⟨h.generated.2.2.2.2.mpr rfl,position _,h.signal.2,single _,h.erased,?_⟩
  rw [encoded]
  exact fun m => ⟨(h.receiver m).1,(h.receiver m).2,h.inside m,h.preserved m⟩

theorem negativeRun (d : Nat) (w : Bits) (e : Canal.Latch.Parity.parity w=false) :
    let v := raw d w
    let x := code.row v
    let c := clock v
    let u := time v
    ¬c.Mark 4 0 (c.row (age v)) ∧ run x u (pin v)=false ∧
      Rings x ∧ Two.steady x ∧ ¬Two.alarm.eventually x ∧
      ∀j,Two.alarm.eventually (view (edited v) j) := by
  have h := valid d w
  rw [e] at h
  refine ⟨fun g => Bool.false_ne_true (h.generated.2.2.2.2.mp g),h.signal.2,?_⟩
  rw [encoded]
  exact ⟨h.silent.1,h.silent.2.1,h.silent.2.2,fun j => (h.reversal j).1.mpr rfl⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Balance
