import Rule30.CompassBellCrestSelectorCascadeTape

namespace Rule30.HiddenTile.Selector.Cascade
open Ruler (frame)

def code (on a b c d : Bool) (p : Tape) : Encoding where
  left := (Next.code on a b c d).left
  right := (Next.code on a b c d).right
  start := fun _ => ray p.length
  data := fun w => List.ofFn (fun i : Fin (size w.length+19+2*p.length) =>
    attach (Next.board on a b c d w) p (ray p.length+↑i.val))

def board (on a b c d : Bool) (p : Tape) := (code on a b c d p).row

theorem encoded (on a b c d : Bool) (p : Tape) (w : List Bool) :
    board on a b c d p w=attach (Next.board on a b c d w) p := by
  funext i
  simp only [board,Encoding.row,code,Next.code,Selector.code,Period.read,List.length_ofFn,
    List.get_eq_getElem,List.getElem_ofFn]
  split
  · rw [lower _ _ _ (by assumption)];simp
  split
  · rw [show ray p.length+↑(i-ray p.length).toNat=i by omega]
  next g =>
    unfold size ray at g
    have z : (↑(510*w.length):Int)+264≤i := by omega
    rw [attach,if_neg (by omega),Next.encoded,Next.raw,if_neg (by omega),Selector.encoded,
      Selector.raw,if_neg (by omega),if_neg (by omega),if_neg (by unfold top;omega),
      lamp,if_neg (by unfold top;omega)]
    congr 1
    unfold top size ray;omega

theorem sole (a b c d : Bool) (p : Tape) (w : List Bool) (i : Int) :
    board true a b c d p w i≠board false a b c d p w i ↔ i=top 0 w.length+89 := by
  rw [encoded,encoded,attach,attach]
  split
  · simp only [ne_eq,not_true_eq_false,false_iff];unfold top;omega
  exact Next.sole _ _ _ _ _ _

def result (x : Row) (w : List Bool) (k : Nat) := run x (date w k) (site w k)

theorem sight (x : Row) (w : List Bool) (k : Nat) :
    result x w k=frame x (date w k) (ray k) := by
  rw [result,frame,show site w k=ray k+↑(date w k) by unfold site ray date;omega]

theorem start (a b c d : Bool) (p : Tape) (w : List Bool) :
    result (board true a b c d p w) w 0=action c d (action a b (pick w)) := by
  rw [encoded,sight,(upper _ _).later _ _ (by unfold ray;omega),
    ←sight,result,date,site,Nat.add_zero,Int.natCast_zero,Int.sub_zero]
  exact Next.value a b c d w

theorem test (x : Row) (w : List Bool) (k : Nat) :
    result x w (k+1)=action
      (frame x (date w k) (ray k-2) ^^ frame x (date w k) (ray k-1))
      (!frame x (date w k) (ray k-2)) (result x w k) := by
  rw [sight,sight,step,show date w (k+1)=date w k+1 by unfold date;omega,
    advance,show ray k-2+1=ray k-1 by omega,show ray k-2+2=ray k by omega]
  exact (show ∀ a b c : Bool,localRule a b c=action (a ^^ b) (!a) c by decide) _ _ _

end Rule30.HiddenTile.Selector.Cascade
