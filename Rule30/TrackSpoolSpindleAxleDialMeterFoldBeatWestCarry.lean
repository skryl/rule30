import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestGauge

/-!
Causal test of a generated carry. In the active counter, substitute
one site of the moving low digit. Its value selects whether the
moving high digit changes between 200 and 204 ticks later.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Carrier (ray)
set_option maxRecDepth 5300
set_option maxHeartbeats 2400000

def capture (t k : Nat) := t+68+4*k
def toggles (x : Row) (t : Nat) := secondary x t ^^ secondary x (t+4)

variable {x : Row} {t k s : Nat} {q d : Bool}

theorem Fan.background (h : Fan x t false false) (k : Nat) :
    Gauge x (capture t k) ∧ Known (ray x (capture t k)) (inner false) := by
  have e := h.wake k
  rw [Bool.and_false] at e
  have u : Known (ray x (t+(12+4*k))) (8,cap false false) := e
  have a := h.main.growth (by omega) u 56
  rw [formInner,show t+(12+4*k)+56=capture t k by unfold capture;omega] at a
  refine ⟨?_,a⟩
  rw [show capture t k=t+(68+4*k) by unfold capture;omega]
  exact h.main.gauge (by omega)

theorem Gauge.reply (h : Gauge x s)
    (e : Known (ray x s) (extend (inner false) q)) :
    primary x (s+200)=q ∧ toggles x (s+200)=(!q) := by
  have r := h.run e 200
  rw [formOuter] at r
  have w : Known (ray x (s+200)) (shaft false q (secondary x (s+200))) := r.extend
  have v := (h.later (k:=200) (by decide)).turn w
  rw [toggles,w.bits.1,v.bits.2]
  cases q <;> cases secondary x (s+200) <;> decide

theorem Fan.carry (h : Fan x t false false) (k : Nat) :
    let s := capture t k
    primary x (s+200)=primary x s ∧ toggles x (s+200)=(!primary x s) := by
  obtain ⟨g,e⟩ := h.background k
  exact g.reply (q:=primary x (capture t k)) e.extend

theorem Fan.substitute (h : Fan x t false false) (k : Nat) (v : Bool) :
    let s := capture t k
    let y := Guard.trial x s (44-↑s) v
    y (44-↑s)=v ∧ (∀j:Int,j≠44-↑s → y j=Rule30.run x s j) ∧
    Rule30.run y 200 (44-↑(s+200:Nat))=v ∧
    (Rule30.run y 200 (132-↑(s+200:Nat)) ^^ Rule30.run y 204 (132-↑(s+204:Nat)))=(!v) := by
  obtain ⟨g,e⟩ := h.background k
  have p := (g.edited (i:=44) (by decide) v).reply (q:=v) (e.replaceEnd v)
  simp only [primary,toggles,secondary,Nat.zero_add,location] at p
  exact ⟨if_pos rfl,fun _ hj=>if_neg hj,p⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
