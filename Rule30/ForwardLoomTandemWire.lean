import Rule30.ForwardLoomTandemTest

/-! Parts of one finite inverse installation, shared by all
four input choices and all interventions. -/
namespace Rule30.ForwardLoom.Tandem
open Seam Watched.Control
open Rejoin (Plan control fits sweep visit Wall)

def last (w : Word) := control tail (tape (script w))
def second (w : Word) := control [(true,false)] (last w)
def bridge (w : Word) := control back (second w)
def initial (w : Word) := control gap (bridge w)
def first (w : Word) := control [(false,true)] (initial w)
def rail (w : Word) := control front (first w)
def input (b c : Bool) (w : Word) := Recall.fromTape (load b c) 48 (rail w)
def west (b c : Bool) (w : Word) :=
  Recall.pre (Recall.frames (load b c)) (Recall.pre (Recall.wait 48) (rail w))
def width (w : Word) := 31*320+310*(w.length+1)

def rowA (s : Trial) (w : Word) := build (shove (initial w) true) (older s)
def receipt (s : Trial) (w : Word) := build (initial w) (written s)
def held (s : Trial) (w : Word) := build (bridge w) (away s)
def nextOffer (s : Trial) (w : Word) := build (shove (last w) true) (join s)
def rowB (s : Trial) (w : Word) := build (shove (last w) true) (inputs s)
def result (s : Trial) (w : Word) := build (last w) (answer s)
def writer (s : Trial) (w : Word) := machine w (state s)

theorem finite (b c : Bool) (w : Word) : Wall (west b c w) (width w) := by
  have h : Wall (tape (script w)) (span (script w)) :=
    fixed _ (by rw [Rejoin.size];omega)
  have z := h.extend (by rw [span,Rejoin.size];omega) tail
  have a := z.extend (by rw [span,Rejoin.size];omega) [(true,false)]
  have d := a.extend (by simp;omega) back
  have f := d.extend (by simp;omega) gap
  have g := f.extend (by simp;omega) [(false,true)]
  have t := g.extend (by simp;omega) front
  have r := t.pre (Recall.wait 48) (by rw [Recall.wait,List.length_replicate])
  have y := r.pre (Recall.frames (load b c)) (by rw [Recall.size];omega)
  obtain ⟨l,m,n,p⟩ := lengths
  simp only [span,Rejoin.size,Recall.size,show (load b c).length=11 by rfl,
    Recall.wait,List.length_replicate,l,m,n,p,List.length_singleton] at y
  intro i
  rw [width]
  apply Eq.trans _ (y i)
  unfold west rail first initial bridge second last
  congr 1
  omega

end Rule30.ForwardLoom.Tandem
