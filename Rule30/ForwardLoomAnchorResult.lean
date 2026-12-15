import Rule30.ForwardLoomAnchorSlice

/-! The new encoder and the original one agree bit for bit,
including on arbitrarily supplied strings. -/
namespace Rule30.ForwardLoom.Anchor
open HiddenTile
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)
open Sieve (Fits raw program beginAt Reaches)

theorem same : compile=Toll.compile := by
  funext w
  exact installed (Toll.inputs w) _

theorem exactCode : code=Toll.code := by rw [code,same];rfl

theorem hard : ¬regular (fun w => Elm.alarm (run (code.row w))) := by
  rw [exactCode]
  exact Toll.hard

theorem fixedMarker : ¬regular (fun w => Elm.detector.eventually (code.row w)) := by
  rw [exactCode]
  exact Toll.fixed

variable {d : Nat} {u v : Toll.Bits} (h : Fits d u v) (b : Bool)

include h in
theorem geometry : (code.data (raw d u v b)).length=Toll.span d := by
  rw [exactCode];exact Toll.geometry h b

theorem works :
    let x := code.row (raw d u v b)
    let q := Toll.reader h b
    let t := Sieve.time d u v
    x=q.x ∧ Toll.simulation.Rel (beginAt d u v b) x ∧ q.Loaded program ∧
    q.tap (Sieve.address d+1)=Toll.ray d ∧
    run x t (Toll.ray d+↑t)=b ∧ run x (Toll.clock d) (Toll.spot d)=b ∧
    (Elm.alarm (run x) ↔ Reaches (beginAt d u v b)) ∧
    (Elm.alarm (run x) ↔ Elm.detector.eventually x) ∧
    (Elm.alarm (run x) ↔ ∃ j,q.RawReport (shape program) 22 j 0) ∧
    (Elm.alarm (run x) ↔ b=true ∧ u.count true=v.count true) := by
  rw [exactCode]
  exact Toll.works h b

include h in
theorem causal (f : u.count true=v.count true) :
    let x := code.row (raw d u v true)
    let t := Sieve.time d u v
    let y := Alder.change x t (Toll.ray d+↑t)
    let z := Alder.change x (Toll.clock d) (Toll.spot d)
    Elm.First (run x) (Toll.date d) ∧ y (Toll.clock d) (Toll.spot d)=false ∧
      ¬Elm.alarm y ∧ ¬Elm.alarm z := by
  rw [exactCode,Toll.installed h true]
  dsimp only
  rw [←Toll.call h true,←Toll.receive h true]
  have g := (Toll.genuine h f).2.2.2.2
  exact ⟨g.1,g.2.2⟩

end Rule30.ForwardLoom.Anchor
