import Rule30.HiddenTileIvyPeriod

/-! Every raw writer and generated child of the infinite
installation uses the same two physical sites. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot older newer)
open Twig (Feed state Rules compile Raw)
open Spruce (reader)
open Birch (At)
open Fir (view)

def window (x : Row) (k : Nat) := Twig.read (orbit x k)
def marked (x : Row) (k : Nat) := Cedar.occupied (window x k)
def value (x : Row) (k : Nat) := Cedar.result (window x k)

variable {x : Row} {f : Feed} {n k : Nat} {i : Slot} {r : Rules}

theorem coordinates (x : Row) (k : Nat) :
    window x k 29=run x (194945*k+15977) (-15216) ∧
    value x k=run x (194945*k+16075) (-15123) := by
  rw [value,window,Twig.read.actual,orbit,←run_add,Cedar.result,Fir.view_run,←run_add]
  exact ⟨rfl,rfl⟩

theorem Aligned.sample (g : Aligned x f n i) (k : Nat) :
    Raw (window x k) (older (state f n i k)) := Twig.raw (g.after k).ready.start.window

theorem Aligned.data (g : Aligned x f n i) (k : Nat) :
    value x k=older (state f n i k) := (g.sample k).2.2.2.1

theorem Aligned.occupied (g : Aligned x f n i) (k : Nat) :
    marked x k ↔ older (state f n i k)=true := (g.sample k).2.2.2.2

theorem Aligned.contacts (g : Aligned x f n i) (h : marked x k) :
    At reader (window x k) 0 0 [] 0 29 ∧
    At reader (window x k) 49 3 [] 98 122 ∧
    run (Mast.flip (window x k) 29) 98 122=false ∧
    ¬reader.Mark 2 1 (Ruler.frame (Mast.flip (window x k) 29) 98) := by
  have w := (g.sample k).1
  rw [(g.occupied k).mp h] at w
  exact ⟨w.writerSite,w.childSite,w.vetoBit,w.veto⟩

theorem Aligned.nextWriter (g : Aligned x f n i) (k : Nat) :
    let j := f (n+k) (Willow.pair (value x k) (run x (194945*k) 7))
    Raw (window x (k+1)) (older j) ∧ run x (194945*(k+1)) 7=newer j := by
  dsimp only
  rw [g.data,(g.stored k).2,Twig.pair.restore]
  exact ⟨g.sample _,(g.stored _).2⟩

theorem Aligned.feedback (g : Aligned x (compile r) n i) (k : Nat) :
    Raw (window x (k+2)) (r (n+k+1) (value x (k+1)) (value x k)) := by
  have q := g.sample (k+2)
  rw [g.data,g.data]
  simp only [state,compile,Twig.step,Willow.pair.left,Willow.pair.right,←Nat.add_assoc] at q ⊢
  exact q

end Rule30.HiddenTile.Ivy
