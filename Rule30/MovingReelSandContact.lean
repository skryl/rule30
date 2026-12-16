import Rule30.MovingReelSandDistance

/-!
A generated register and an unmarked one can face exactly the
same unbounded residual code. One high earlier suffices to prepare
the marked copy. The separate one-site edit tests sensitivity.
-/
namespace Rule30.MovingReel.Sand
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare (lit)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade (Low)

def set (u : Word) := run (code (true::u)) 143

theorem installed (u : Word) : Stored (set u) u true :=
  (initial (true::u)).next (by decide)

theorem contrast (u : Word) :
    Low (set u) (code u) ∧ set u 9=true ∧ code u 9=false ∧
    (tape u true)[port u]?=some (set u 9) ∧ (tape u false)[port u]?=some (code u 9) := by
  have h := (installed u).read
  have g := (initial u).read
  exact ⟨h.2,h.1,g.1,by rw [mark,h.1],by rw [mark,g.1]⟩

theorem causal {u : Word} {a : Bool} (h : u.count true=a.toNat) (v : Word) :
    let z := run (code (u++true::v)) (143*u.length)
    z 5=true ∧ z 9=a ∧ run z 11 6=a ∧ run (Spark.altered z) 11 6=(!a) ∧
      ∀k≤20,(lit (run z k) ↔ a=true ∧ k=20) ∧
        (lit (run (Spark.altered z) k) ↔ a=false ∧ k=20) := by
  dsimp only
  rw [←boot,←run_add,←(Spark.dates u.length).1]
  exact Spark.causal h v

end Rule30.MovingReel.Sand
