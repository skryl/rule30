import Rule30.CompassBellCrestBorrowTag
import Rule30.HiddenTileTurnLogic

/-!
A tagged Turn installation with fixed false input. All sites strictly
east of the first contact are unconstrained in the Turn invariant.
-/
namespace Rule30.HiddenTile.Turn
open Restart (Bits)
open HistoryTag (attach cap)

def prepend (e : Encoding) : Encoding where
  left := e.left
  right := e.right
  start w := e.start (false::w)
  data w := e.data (false::w)

theorem pre (e : Encoding) (w : Bits) (i : Int) :
    (prepend e).row w i=e.row (false::w) i := rfl

def zero (f : Bits → List Command) := prepend (code f)

variable (f : Bits → List Command) (w : Bits)

theorem capZero : cap (zero f) w=first (f w).length+1 := by
  simp only [cap,zero,prepend,code,Restart.install,List.tail_cons,List.length_ofFn]
  unfold first origin port Buffer.center Restart.base
  omega

theorem tagSize :
    ((attach (zero f)).data w).length=23138+24623*(f w).length+2*w.length+2 := by
  have p := capZero f w
  have q : ((zero f).data w).length=23138+24623*(f w).length := by
    simp only [zero,prepend];exact (bounds f w false).2
  have g : 0≤cap (zero f) w := by rw [p];unfold first origin port Buffer.center;omega
  rw [HistoryTag.extent,HistoryTag.tip]
  unfold cap at *
  omega

theorem tagged :
    State ((attach (zero f)).row w) (margin (f w).length) false (f w) := by
  have p := initial f w false
  have g (i : Int) (l : i≤origin (margin (f w).length) (f w).length) :
      (attach (zero f)).row w i=(code f).row (false::w) i :=
    by rw [HistoryTag.below _ _ (by rw [capZero,first];omega)];exact pre _ _ _
  refine ⟨(g _ (Int.le_refl _)).trans p.1,fun i l => (g _ (by omega)).trans (p.2 i l)⟩

end Rule30.HiddenTile.Turn
