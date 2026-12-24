import Rule30.BobbinLogicDepthCarryEnable

/-! The change on Z identifies a zero answer of the adjacent scan. Both the prediction and the next write are measured in a fixed neighborhood of the moving answer. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
open Carrier (ray)
open Range (Admits Pulse Inputs)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

open Depth.Trace Depth.Trace.Launch

def updateBit (z : Row) (r d : Nat) :=
  atSite z r (d+4) ^^ atSite z (r-2) (d+4)

def Tell (z : Row) (q t d : Nat) :=
  let r := q+t
  let u := atSite z (r-2) (d+1)
  let x := atSite z (r-2) (d+2)
  let y := atSite z (r-2) (d+3)
  let w := Bridge.east z q
  (u=true ↔ Input.Mark w (d+1)) ∧
    updateBit z r d=gate u x y ∧
    (updateBit z r d=true ↔ u=true ∧ atSite z (r+extra d) (d+3)=false) ∧
    (u=true → Input.Seen w (lag (d+1)) ∧ Input.address w (lag (d+1))=d+1 ∧
      firstAnswer w (d+1)=atSite z (r+extra d) (d+3) ∧
      atSite z (r+extra d) (d+3)=(x ^^ y))

theorem tell {z : Row} (k n : Nat) (g : Admits false false (depth false false k) z) :
    Tell z (resetTick k n) (Launch.duration k) (depth false false k) := by
  let d := depth false false k
  let q := resetTick k n
  let r := q+Launch.duration k
  let w := Bridge.east z q
  have a := accept k n g
  have f := (raw k n g).1
  have b := branch k n g
  dsimp only [Report] at f
  have u : updateBit z r d=setting z (r-2) d := by
    unfold updateBit
    have f' : atSite z r (d+4)=(atSite z (r-2) (d+4) ^^ setting z (r-2) d) := f.2
    rw [f']
    exact (show ∀x y : Bool,((x ^^ y) ^^ x)=y by decide) _ _
  have t : firstAnswer w (d+1)=atSite z (r+extra d) (d+3) := neighbor z q d
  have j : updateBit z r d=true ↔
      atSite z (r-2) (d+1)=true ∧ atSite z (r+extra d) (d+3)=false := by
    rw [u,← t]
    exact (congrArg (· = true) f.1).to_iff.trans
      (b.trans (and_congr a.symm Iff.rfl))
  refine ⟨a,u,j,?_⟩
  intro y
  have c : Input.Controller w := by
    have h := g
    rw [←(selected k n).2] at h
    unfold w q
    rw [joinAt]
    exact Input.returnAt (readyPatch h) _
  have e := Input.locate c (a.mp y)
  refine ⟨e.1,e.2,t,?_⟩
  have m : ∀x y z : Bool, (gate true x y=true ↔ true=true ∧ z=false) → z=(x ^^ y) := by decide
  rw [u,setting,y] at j
  exact m _ _ _ j

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
