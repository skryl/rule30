import Rule30.HiddenTileYewSignal

/-! Finite initial patches, blank on both sides. The suffix is
recovered from a single final snapshot. The data addresses are
relative to that snapshot's origin. -/
namespace Rule30.HiddenTile.Yew
open Difference.Pivot.Port (Card)
open Fir (view)

def code (q : Card) : Encoding where
  left := ⟨[false],by decide⟩
  right := ⟨[false],by decide⟩
  start cs := -↑(size cs.length)
  data cs := List.ofFn fun i : Fin (size cs.length) => ground q cs (-↑(size cs.length)+↑i.val)
def origin (q : Card) (cs : List Bool) :=
  view (run ((code q).row cs) (time cs)) (place cs)

variable {q : Card} {b : Bool} {cs : List Bool} {x : Row}

theorem installed (q : Card) (cs : List Bool) : Ready ((code q).row cs) q cs := by
  intro i l h
  rw [Encoding.row]
  simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · omega
  split
  · rw [show -↑(size cs.length)+↑(i- -↑(size cs.length)).toNat=i by omega]
  omega

theorem length (q : Card) (cs : List Bool) : ((code q).data cs).length=size cs.length := by
  simp [code]

theorem decode (q : Card) (cs : List Bool) :
    unpack q (origin q cs) cs.length=cs := by
  rw [origin,←orbit]
  exact (installed q cs).decode

theorem output (q : Card) (cs : List Bool) :
    Spruce.Window (Oak.window (origin q cs)) (q.use (origin q cs 0)) ∧
    (Cedar.occupied (Oak.window (origin q cs)) ↔ q.use (origin q cs 0)=true) := by
  rw [origin,←orbit]
  exact (installed q cs).done.raw

theorem Ready.selector (g : Ready x q (b::cs)) :
    collect x (b::cs) 0=(!(cs.getLast?.getD b)) := by
  induction cs generalizing b x with
  | nil => exact (g.listen 0).2
  | cons a cs ih =>
    rw [collect,ih g.next]
    rw [List.getLast?_cons];rfl

theorem selector (q : Card) (b : Bool) (cs : List Bool) :
    origin q (b::cs) 0=(!(cs.getLast?.getD b)) := by
  rw [origin,←orbit]
  exact (installed q (b::cs)).selector

theorem physical (x : Row) (cs : List Bool) (i : Int) :
    signal (collect x cs) i=
    run x (time cs+12965+reach i) (place cs-8695+i+↑(reach i)) := by
  rw [signal,Ruler.frame,outlet,Fir.view_run,orbit,Fir.view_run,
    ←run_add,Fir.view_run,←run_add,view,view]
  congr 1;omega

theorem gate (q : Card) (b : Bool) (h : Full cs) :
    let i := rack q cs
    run ((code q).row (b::cs)) (time (b::cs)+12965+reach i)
      (place (b::cs)-8695+i+↑(reach i))=
    ((!b) ^^ q.use (origin q (b::cs) 0) ^^ reverse i) := by
  dsimp only
  rw [←physical,origin,←orbit]
  exact (installed q (b::cs)).xor h

end Rule30.HiddenTile.Yew
