import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestPreset

/-!
Append the six-instruction counter load to an arbitrary accumulator
prefix. The raw signed counter begins at the prescribed count and
then moves according to the actual result of the prefix.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Rule30.Transit.West
open Carrier (ray)
set_option maxRecDepth 5300
set_option maxHeartbeats 2000000

def loadedAt (n : Nat) (w : Script) := n+16*w.length+103

variable {x : Row} {t n : Nat} {b d q : Bool} {w : Script}

theorem sameTape {m : Nat} (w : Script) (e : n%4=m%4) :
    Gates.tape n w=Gates.tape m w := by
  rw [Gates.tape,Gates.tape,show Gates.phase (n+7)=Gates.phase (m+7) by
    apply Fin.ext;simp only [Gates.phase];omega]

theorem Loaded.presetInput (h : Loaded x n (w++preset d q) b) :
    Loaded x (n+16*w.length) (preset d q) (Gates.result w b) := by
  have e := h.cut w (preset d q) rfl
  rw [sameTape (m:=n+16*w.length) _ (by omega)] at e
  exact e

theorem Loaded.load (h : Loaded x n (w++preset d q) b) (l : 4∣n) :
    Initialized x (loadedAt n w) (Gates.result w b) d q :=
  h.presetInput.initialized (by omega)

theorem Ready.atZero (h : Ready x n w b) (l : 4∣n) : Loaded x 0 w b := by
  rw [Loaded,show ray x 0=x by funext i;simp [ray,Rule30.run]]
  have a := h.left
  rw [identical _ (j:=0) (by omega),sameTape (m:=0) _ (by omega)] at a
  exact ⟨a,h.data⟩

theorem Initialized.initial (h : Initialized x t b d q) :
    fast x (visit t 0)=q ∧ slow x (visit t 0)=d := by
  have a := (h.emit.atPoll 0).line h.state
  rwa [show (b == (b == d))=d by cases b<;>cases d<;>decide] at a

theorem Initialized.count (h : Initialized x t b d q) (k : Nat) :
    value x (visit t k)=(q.toNat+2*d.toNat+(if b then 1 else 3)*k)%4 := by
  rw [h.emit.current,show value x (visit t 0)=q.toNat+2*d.toNat by
    rw [value,h.initial.1,h.initial.2]]

theorem Initialized.gates (h : Initialized x t b d q) (f : Fin 256) :
    ray x (moment t 0) (Panel.site f)=Panel.eval f b d q := by
  have a := (h.emit.panel 0).2.2.2.2 f
  rwa [h.initial.1,h.initial.2] at a

theorem Initialized.data (h : Initialized x t b d q) :
    let r := moment t 0
    ray x r 15=b ∧ slow x r=d ∧ fast x r=q := by
  obtain ⟨_,u,v,l,_⟩ := h.emit.panel 0
  exact ⟨u,v.trans h.initial.2,l.trans h.initial.1⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
