import Rule30.HiddenTileTwigOut
import Rule30.HiddenTileTwigLift

/-! One core accepts a four-state packet. Either occupied edit
clears the writer bit, preserving the independent second bit. -/
namespace Rule30.HiddenTile.Twig
open Willow (Slot pair older)
open Two.Feedback.Five (Held)
open Fir (view)
open Recurrent (frame)
open Reed (history)

def core (y : Row) := entry.load (load (view (source 0 y) 15847))
def Start (x : Row) (i : Slot) (y : Row) := Held x (core y) (first i)
def guard (x : Row) := view (run x 15847) (-15853)
def tape (x : Row) := view (guard x) 668

variable {x y : Row} {i : Slot} {r : Bool} {d j : Nat}

theorem source.same (i : Slot) (y : Row) (k : Int) (l : k<13) :
    source i y k=source 0 y k := by
  rw [source,source]
  split
  · rfl
  rw [Mast.row,Mast.row]
  split
  · rfl
  rw [seed,seed,Nat.testBit_two_pow_mul_add _ (by decide),Nat.testBit_two_pow_mul_add _ (by decide),
    if_pos (by omega),if_pos (by omega)]

theorem source.high (i : Slot) (y : Row) (k : Int) (l : 13≤k) :
    source i y k=(pulse i).testBit (k-13).toNat := by
  rw [source,if_neg (by omega),Mast.row,if_neg (by omega),seed,
    Nat.testBit_two_pow_mul_add _ (by decide),if_neg (by omega)]
  congr 1;omega

theorem location (x : Row) :
    guard x=view (run (frame x 1) 15834) (-15847) := by
  have e : frame x 1=view (run x 13) (-6) := by
    funext k
    rw [frame,view]
    congr 1;omega
  funext k
  rw [guard,e,Fir.view_run,←run_add,view,view,view];congr 1;omega

theorem Start.ready (g : Start x i y) : Ready (guard x) i y := by
  have a := loaded (y:=view (source 0 y) 15847) g
  intro k u
  rw [location,view]
  by_cases l : k<13
  · rw [a.1 _ (by omega),view,source.same i _ _ l,show (15847:Int)+(-15847+k)=k by omega]
  rw [source.high _ _ _ (by omega),
    show (-15847:Int)+k= -15834+↑(k-13).toNat by omega,a.2 _ (by omega)]

theorem Start.window (g : Start x i y) : Spruce.Window (tape x) (older i) := by
  intro k l
  rw [tape,view,g.ready _ (by omega),source,if_neg (by omega),Mast.row,if_neg (by omega),
    ←aperture,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,Nat.testBit_shiftRight,
    show ((668:Int)+(0+↑k)).toNat=668+k by omega]

theorem Start.output (g : Start x i y) :
    Held (view (run x 23249) (-15856)) y (last i) := by
  have h : view (run (guard x) 7402) (-3)=view (run x 23249) (-15856) := by
    funext k
    rw [guard,Fir.view_run,←run_add,view,view,view];congr 1;omega
  rw [←h]
  exact g.ready.output

def edit (x : Row) (d j : Nat) := Alder.change x (15847+d) (-15853+↑j)

theorem Start.changed (g : Start x (pair true r) y) (e : Strike d j) :
    Held (view (edit x d j 23249) (-15856)) y (last (pair false r)) := by
  have h : view (history (guard x) d j 7402) (-3)=view (edit x d j 23249) (-15856) := by
    funext k
    rw [guard,Fir.view_history,←Alder.resume,view,view,view,edit]
    congr 1;omega
  rw [←h]
  exact g.ready.veto e

end Rule30.HiddenTile.Twig
