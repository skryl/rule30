import Rule30.DoubleTapePentRadixSevenQueue

/-! Editing one output or editing its successor input. The commands
and all other cells at the edit are untouched. Both experiments put
exactly the same state into the second following launch. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Seven
open Hub (first second third replace)
open Three (word)

def middle (i : Value) (b : Bool) := word i (first i) b (third i)
def onWrite (x : Row) (b : Bool) := replace (run x 67104) 1130 b
def onRead (x : Row) (b : Bool) := replace (run x 61800) 3578 b

variable {x y : Row} {z : Int} {p : Script} {i : Value} {n : Nat}

theorem Trio.middle (g : Trio x z y i) (b : Bool) :
    transfer x z (first i) b (third i)=run (replace (run x 1326) (z-612) b) 1326 := by
  have e : first (Hub.shift (Hub.shift i (first i)) b)=third i :=
    (by decide : ∀j : Value,∀c : Bool,first (Hub.shift (Hub.shift j (first j)) c)=third j) i b
  have h := (g.last (first i) b).same
  rw [e] at h
  rw [transfer,h,pairRow,g.firstRow,hop]

theorem Ready.onWrite (g : Ready x p n i) (b : Bool) :
    Ready (run (Seven.onWrite x b) 2433) p (n+1) (middle (update (p n) i) b) := by
  let j := update (p n) i
  have h := (g.changeOutput (first j) b (third j)).1
  change Ready (saved x (first (update (p n) i)) b (third (update (p n) i))) _ _ _ at h
  rwa [saved,g.round.output.middle,←run_add,←run_add] at h

theorem Ready.onRead (g : Ready x p n i) (b : Bool) :
    Ready (run (Seven.onRead x b) 7737) p (n+1) (update (p n) (middle i b)) := by
  have h := (g.changeInput (first i) b (third i)).2.1
  rwa [edited,g.round.input.middle,←run_add,←run_add,←run_add] at h

theorem Ready.matched (g : Ready x p n i) (b : Bool) (t : Nat) :
    let a := run (Seven.onWrite x b) (2433+period)
    let c := run (Seven.onRead (run x period) b) 7737
    run a t sensor=run c t sensor ∧
    (detector.fires (run a t) ↔ detector.fires (run c t)) := by
  dsimp only
  rw [run_add _ 2433]
  have u := (g.onWrite b).next
  have v := g.next.onRead b
  constructor
  · apply Decidable.byContradiction
    intro h
    have d := (Station.Ready.compare u v t).mp h
    exact d.2 rfl
  rw [Station.Ready.spatial u,Station.Ready.spatial v]

end Rule30.HiddenTile.Holly.Home.Radix.Seven
