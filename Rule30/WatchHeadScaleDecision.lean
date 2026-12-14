import Rule30.WatchHeadScaleReport

/-!
Comparison of the changed U and unchanged V. At every ordering,
the three-site observer supplies an exact decision. When the left
length is at most the right length, this also controls a separate
pair of literal writes ten ticks after the meeting.
-/
namespace Rule30.HeadScale
open HeadCascade (nor Gate Written)
open HeadCompare (writeX replace)

theorem Channel.writer {v : Row} {c : Input} {q : Bool}
    (h : Channel v c q) (a : c.low≤c.high) :
    let e := if c.high=c.low then q else false
    Gate (run v c.gate) (-17) c.k e ∧ run v c.gate 0=(!e) ∧
    Written (run v (c.gate+10)) (-7) (writeX c.k e) e := by
  have b : v (HeadCascade.right 0 c.high)=nor (!q) false := by
    simpa [nor] using h.source
  have g : Gate (run v c.gate) (-17) c.k
      (HeadCascade.equal c.high c.low (!q) false) := (h.ordered a).decision b
  rw [HeadCascade.test,show nor (!q) false=q by simp [nor]] at g
  dsimp only
  rw [run_add]
  exact ⟨g,g.read.2,g.write⟩

namespace Input
variable (c : Input)

theorem report : ∃ t, Report (run c.seed 1473) t c.equal := by
  rw [c.gap]
  exact c.launch.report

theorem write (a : c.low≤c.high) :
    run c.seed (1473+c.gate) 0=(!c.equal) ∧
    Written (run c.seed (1473+(c.gate+10))) (-7) (writeX c.k c.equal) c.equal := by
  rw [run_add,run_add,c.gap]
  exact (c.launch.writer a).2

theorem altered (a : c.high=c.low) (x y : Bool) :
    let v := step (replace (run c.seed 1472) (c.source-1) x y)
    let e := nor x y
    Report v (c.gate-1) e ∧
    Written (run v (c.gate+10)) (-7) (writeX c.k e) e := by
  have h := c.changed x y
  have p := h.left_first (by omega)
  have f := (h.writer (by omega)).2.2
  rw [if_pos a] at p f
  exact ⟨p,f⟩

theorem read (r : Nat) (g : radius c.state c.p 2≤r) :
    let old := decode c.seed r
    let now := decode (run c.seed 736) r
    let after := decode (run c.seed 1472) r
    let z := run c.seed 1473
    now.a 2=old.a 2+1 ∧ now.a 3=old.a 3 ∧
    (if now.bits.pick then after.a 0=now.a 0+1 ∧ after.a 1=now.a 1
     else after.a 0=now.a 0 ∧ after.a 1=now.a 1+1) ∧
    z c.source=now.bits.pick ∧ ∃ t, Report z t (decide (now.a 2=now.a 3)) := by
  have h : radius c.state c.p 1≤r := by unfold radius seat HeadRates.tick at *;omega
  have p : radius c.state c.p 0≤r := by unfold radius seat HeadRates.tick at *;omega
  have q : decode (run c.seed 736) r=c.state.visit 1 := (c.running 1).parsed r h
  have t : decode (run c.seed 1472) r=c.state.visit 2 := (c.running 2).parsed r g
  dsimp only
  rw [c.initial.parsed _ p,q,t,c.upper.1,c.upper.2.1,c.upper.2.2]
  exact ⟨rfl,rfl,c.pick,c.launch.source,c.report⟩

end Input
end Rule30.HeadScale
