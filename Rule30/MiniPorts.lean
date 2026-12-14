import Rule30.MiniFunctions

/-!
Put a selectable value in the first pending target. At this tick
the whole row differs from the baseline just at that one cell.
The distant first departure can be selected independently.
-/
namespace Rule30.Diagonal.Packets.Mini.Contact
open Ground (right)
open Packet

def pre (x : Bool) : Records := [(true,x)]
def board (x : Bool) := row (pre x) true
def source (x : Bool) := right (board x) 9
def pair (x h : Bool) := Forward.put (source x) (-25696) (!h)

theorem baseline : board true = base := by
  have f : cards (pre true) = cards [] := renew.symm
  unfold board base row initial raw
  rw [f]

theorem single (x : Bool) : source x = Forward.put (right base 9) (-16) x := by
  have e : run (board x) 9 = Forward.put (run (board true) 9) (-7) x :=
    replacement true [] [] true true x
  rw [baseline] at e
  funext i
  rw [source,Ground.right,e,Forward.put,Forward.put]
  by_cases f : i= -16
  · rw [if_pos (by omega),if_pos f]
  rw [if_neg (by omega),if_neg f]
  rfl

theorem first_marker (x : Bool) : eval (pre x) true 1 = !x := by cases x <;> rfl

theorem last_marker (x : Bool) : eval (pre x) true 641 = !x :=
  (twice (pre x) true 1 (by simp [pre]) 320).trans (first_marker x)

theorem input (x : Bool) : eval (pre x) true 642 = x := by
  rw [show 642=641+1 by decide,flips _ _ _ (by simp [pre]),last_marker,Bool.not_not]

theorem original (x : Bool) : pair x true = source x := by
  have e : source x (-25696)=false := by
    rw [single,Forward.put,if_neg (by decide)]
    exact (first 9 (by decide)).1
  funext i
  rw [pair,Forward.put]
  split
  · rename_i h;rw [h,e];rfl
  rfl

theorem parallel (x : Bool) (t : Nat) (ht : t≤17939) (i : Int) (hi : i≤ -25694) :
    right (source x) t i = right (right base 9) t i := by
  by_cases early : t<19
  · rw [single]
    apply Spatial.cone
    intro l hl
    rw [Forward.put,if_neg (by omega)]
  rw [source,← Ground.add,← Ground.add]
  let q := (9+t)/28
  let d := (9+t)%28
  have e : 9+t=28*q+d := by unfold q d;omega
  have late : (pre x).length ≤ q := by rw [show (pre x).length=1 by rfl];unfold q;omega
  rw [e,follow,follow base]
  apply Spatial.cone
  intro l hl
  have b : i+40*q+l≤ -4 := by unfold q d at *;omega
  exact (standard (pre x) true _ late _ b).trans (stable_base q _ b).symm

theorem port_region (x : Bool) :
    Has (right (pair x false) 17939) (-25736) 98 (packet x) := by
  have h : Has (right (pair x false) 17939) (-25736) 41 resultBits := by
    intro i hi
    rw [show pair x false=Forward.put (source x) (-25696) true by rfl,
      same_flip (parallel x) _ (by decide) _ (by omega)]
    exact long i hi
  have g := at_front (pre x) true 641
  dsimp only at g
  rw [last_marker] at g
  have f := border _ _ (standard _ _ _ (by simp [pre] : (pre x).length≤641)) g
  have b : Has (right (pair x false) 17939) (-25736+↑(41:Nat)) 57 (rim x) := by
    intro i hi
    have a : right (pair x false) 17939 (-25736+↑(41:Nat)+i) =
        right (source x) 17939 (-25736+↑(41:Nat)+i) := by
      apply Spatial.cone
      intro l _
      rw [pair,Forward.put,if_neg (by omega)]
    rw [a,f _ hi,front,source,← Ground.add,
      show (-55:Int)+i-40*↑(641:Nat)= -25736+↑(41:Nat)+i by omega]
    rfl
  exact h.append b

end Rule30.Diagonal.Packets.Mini.Contact
