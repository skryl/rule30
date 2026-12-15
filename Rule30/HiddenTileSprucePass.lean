import Rule30.HiddenTileSpruceContact

/-! The result of one generated launch becomes the actual tape
of the next Queue writer. No coordinate of this second tape is
set between the two launches. -/
namespace Rule30.HiddenTile.Spruce
open Rotor.Front.Pair.Compass.Queue
open Birch (At)
open Fir (view Output)
open Reed (history)
open Ruler (frame)

def Start (x : Row) (b : Bool) (y : Row) := Pine.Ready x true b (push 1 1834 y)
def transfer (z : Row) := view (run z 1834) (-1178)
def second (x : Row) := view (run x 6157) (-1178)
def erased (x : Row) (t j : Nat) := view (history x t j 6157) (-1178)

variable {x y : Row} {b : Bool}

theorem connected (g : Output x b (push 1 1834 y)) :
    Window (transfer x) b := (Input.arrival (j:=1) (s:=b) (y:=y) g).2.2

theorem Start.copied (g : Start x b y) : Window (second x) b := by
  have p := connected (Pine.Ready.output g)
  rw [transfer,←run_add] at p
  exact p

theorem Start.edits (g : Start x true y) :
    Window (erased x 6 72) false ∧ Window (erased x 790 849) false := by
  have p := connected (Pine.Ready.writer g)
  have q := connected (Pine.Ready.child g)
  rw [transfer,←Birch.editResume _ _ _ 4323 1834 (by decide)] at p q
  exact ⟨p,q⟩

theorem Start.same (g : Start x b y) :
    let z := second x
    (Pine.reader b).Mark 3 2 (frame x (2*Flare.Retry.last false b)) ↔
      ∃ t,reader.RawMove [1,0] (frame z 0) t ∧ reader.Mark 2 1 (frame z (2*t)) := by
  dsimp only
  rw [g.copied.decides,source,Pine.Ready.mark g]

theorem Start.contacts (g : Start x true y) :
    At (Pine.reader true) x 3 3 [] 6 72 ∧ At (Pine.reader true) x 395 6 [] 790 849 ∧
    At reader (second x) 0 0 [] 0 29 ∧ At reader (second x) 49 3 [] 98 122 :=
  ⟨Pine.Ready.writerSite g,Pine.Ready.childSite g,g.copied.writerSite,g.copied.childSite⟩

theorem Start.bits (g : Start x b y) :
    run x 6157 (-1149)=b ∧ run x 6255 (-1056)=b := by
  have z := g.copied.lastBit
  rw [second,Fir.view_run,←run_add,view] at z
  exact ⟨g.copied.firstBit,z⟩

theorem Start.vetoes (g : Start x true y) :
    history x 6 72 6255 (-1056)=false ∧ history x 790 849 6255 (-1056)=false ∧
      run (Mast.flip (run x 6157) (-1149)) 98 (-1056)=false := by
  have a := g.edits.1.lastBit
  have b := g.edits.2.lastBit
  rw [erased,Fir.view_run,←Birch.editResume _ _ _ 6157 98 (by decide),view] at a b
  have z := g.copied.vetoBit
  have e : Mast.flip (second x) 29=view (Mast.flip (run x 6157) (-1149)) (-1178) := by
    funext i
    rw [Mast.flip,second,view,view,Mast.flip]
    split
    · rw [if_pos (by omega)]
    rw [if_neg (by omega)]
  rw [e,Fir.view_run,view] at z
  exact ⟨a,b,z⟩

end Rule30.HiddenTile.Spruce
