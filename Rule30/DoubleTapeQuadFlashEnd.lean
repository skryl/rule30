import Rule30.DoubleTapeQuadFlashGap

/-!
A hypothetical late alarm would launch a right-going lane.
Its nine-cell head would land in an undisturbed interval of the
closing loop, or inside the permanent western stock.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Flash
open Ruler Routing.Op Watch Lens
set_option Elab.async false

def cap := Report.closing.make Three.Finish.last
def End (x : Row) (q : State) := Down x cap ∧ Mode x q

variable {x : Row} {q r : State} {t u : Nat}

theorem End.finish (e : End x q) :
    Signal x 572 195 ∧ Three.Down (run x 3330) Three.Finish.last ∧
      Three.Mode (run x 3330) (Report.bit q) := by
  obtain ⟨a,g⟩ := transfer (f:=Report.result) e.1 e.2
  exact ⟨table_signal (Watch.site (f:=Report.result) e.1 e.2),a,Report.project g⟩

theorem exclude (e : End (run x u) q) (le : u≤t+2972) :
    ¬(alarm r).fires (run x t) := by
  intro p
  obtain ⟨a,f,m⟩ := e.finish
  rw [←run_add] at f m
  by_cases early : t+1000<u
  · obtain ⟨w,j,l,k,g,h,z⟩ := (fires.mp p).travel 375 (by decide) (by decide)
    apply z
    rw [←run_add]
    exact a.shift.stripe (by omega) (by unfold cells;omega) (by omega) (Or.inr (by omega))
  obtain ⟨w,j,l,k,g,h,z⟩ := (fires.mp p).travel 460 (by decide) (by decide)
  apply z
  let n := t+w-(u+3330)
  have lt : 303<n := by unfold n;omega
  refine ⟨95+(j-n)+11*n,?_⟩
  intro i hi
  rw [←run_add,show t+w=u+3330+n by unfold n;omega,run_add,Three.Finish.away f m lt _ (by omega),
    stock]
  exact bit.same (by omega)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Flash
