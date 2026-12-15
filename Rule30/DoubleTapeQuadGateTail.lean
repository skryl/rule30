import Rule30.DoubleTapeQuadGatePacket
import Rule30.DoubleTapeQuadReportCode

/-!
A disabled final guard protects the join to an eastbound stock
marker. Every possible later occurrence would force another
four-state release after the marker has left for good.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate
open Ruler Watch
set_option Elab.async false

def quiet : Probe := ⟨false,0⟩
def cap (k : Nat) := mount k quiet (Report.closing.make Three.Finish.last)
def stop (k : Nat) := delay k+3330

variable {x : Row} {k t : Nat} {q : State} {u : Three.State} {f : Map}

theorem terminal (d : Down x (cap k)) (h : Mode x q) :
    Window k quiet x q ∧ Three.Down (run x (stop k)) Three.Finish.last ∧
      Three.Mode (run x (stop k)) (Report.bit q) := by
  obtain ⟨v,a,b⟩ := issue (k:=k) (p:=quiet) d h
  obtain ⟨e,g⟩ := transfer (f:=Report.result) a b
  rw [stop,run_add]
  exact ⟨v,e,Report.project g⟩

theorem excluded (d : Three.Down x Three.Finish.last) (v : Three.Mode x u)
    (late : 303<t) (s : Site (run x t) f q) : False := by
  obtain ⟨y,l,_,e⟩ := s.complete
  have a : Fits y (-287) 285 Report.code := Seal.fixed l exit_safe Report.checked.1 rfl
  let p := (95+(-287:Int)+106+10*t)%101
  apply Report.checked.2.1 ⟨p.toNat,by unfold p;omega⟩
  intro i
  have w := a (106+i.val) (by omega)
  rw [←e _ (by omega),Three.Finish.away d v late _ (by omega),stock] at w
  refine w.symm.trans (bit.same ?_)
  dsimp [p]
  omega

theorem silent (d : Down x (cap k)) (h : Mode x q) (big : 2≤k) (t : Nat) :
    ¬(alarm (2*k)).fires (run x t) := by
  obtain ⟨a,c,m⟩ := terminal d h
  by_cases low : t<3330
  · exact Window.before a (by omega) low
  intro report
  have e := fires.mp report
  by_cases near : t-3330≤3330*(2*k)
  · have f := e.first
    rw [show t=3330+(t-3330) by omega,run_add] at f
    have z := Begin.gap a f near
    rw [show t=3330 by omega,Window.check a] at report
    exact absurd report.1 (by decide)
  obtain ⟨s,w⟩ := e.at_slot (Nat.le_refl _)
  rw [←run_add,show t+3330*(2*k)=stop k+(t-13320) by unfold stop delay;omega,run_add] at w
  exact excluded c m (by omega) w

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate
