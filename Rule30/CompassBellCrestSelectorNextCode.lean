import Rule30.CompassBellCrestSelectorNextCycle

namespace Rule30.HiddenTile.Selector.Next
open Ruler (frame)

def raw (on a b c d : Bool) (w : List Bool) : Row := fun i =>
  if -19≤i ∧ i<30 then (layer a b c d (phase w.length)).testBit (i+19).toNat
  else Selector.board on a b w i

def code (on a b c d : Bool) : Encoding where
  left := (Selector.code on a b).left
  right := (Selector.code on a b).right
  start := fun _ => -19
  data := fun w => List.ofFn (fun i : Fin (size w.length+19) => raw on a b c d w (↑i.val-19))

def board (on a b c d : Bool) := (code on a b c d).row

theorem encoded (on a b c d : Bool) (w : List Bool) :
    board on a b c d w=raw on a b c d w := by
  funext i
  simp only [board,Encoding.row,code,Selector.code,Period.read,List.length_ofFn,
    List.get_eq_getElem,List.getElem_ofFn]
  split
  · rw [raw,if_neg (by omega),Selector.encoded,Selector.raw,if_pos (by omega)];simp
  split
  · rw [show (↑(i-(-19)).toNat:Int)-19=i by omega]
  next g =>
    unfold size at g
    have z : (↑(510*w.length):Int)+264≤i := by omega
    rw [raw,if_neg (by omega),Selector.encoded,Selector.raw,if_neg (by omega),
      if_neg (by omega),if_neg (by unfold top;omega),lamp,if_neg (by unfold top;omega)]
    congr 1
    unfold top size;omega

theorem sole (a b c d : Bool) (w : List Bool) (i : Int) :
    board true a b c d w i≠board false a b c d w i ↔ i=top 0 w.length+89 := by
  rw [encoded,encoded,raw,raw]
  split
  · simp only [ne_eq,not_true_eq_false,false_iff];unfold top;omega
  exact Selector.sole a b w i

theorem lower (on a b c d : Bool) (w : List Bool) :
    Strip (board on a b c d w) (-19) 49 (layer a b c d (phase w.length)) := by
  intro i hi
  rw [encoded,raw,if_pos (by omega),show ((-19:Int)+↑i+19).toNat=i by omega]

theorem frozen (on a b c d : Bool) (w : List Bool) (t : Nat) :
    ∀ i≥30,frame (board on a b c d w) t i=frame (Selector.board on a b w) t i := by
  induction t with
  | zero =>
    intro i hi
    rw [Ruler.origin,Ruler.origin,encoded,raw,if_neg (by omega)]
  | succ t ih =>
    intro i hi
    rw [advance,advance,ih _ hi,ih _ (by omega),ih _ (by omega)]

theorem ready (a b c d : Bool) (w : List Bool) :
    Contact (frame (board true a b c d w) (arrival w)) (-19) a b c d (pick w) := by
  have q := installed a b w
  apply selected (lower _ _ _ _ _ _) _ (chooser w)
  · obtain ⟨i,l,e⟩ := q.contact.2
    refine ⟨i,l,?_⟩
    intro k hk
    rw [frozen _ _ _ _ _ _ _ _ (by omega)]
    exact e k hk
  intro t h k hk
  rw [frozen _ _ _ _ _ _ _ _ (by omega)]
  exact q.wait t h k hk

theorem receive (a b c d : Bool) (w : List Bool) :
    Contact (run (board true a b c d w) (arrival w)) (↑(arrival w)-19) a b c d (pick w) := by
  obtain ⟨u,i,l,g⟩ := ready a b c d w
  refine ⟨?_,i,l,?_⟩
  · intro k hk
    rw [show ↑(arrival w)-19+↑k=(-19:Int)+↑k+↑(arrival w) by omega]
    exact u k hk
  intro k hk
  rw [show ↑(arrival w)-19+49+↑k=(-19:Int)+49+↑k+↑(arrival w) by omega]
  exact g k hk

end Rule30.HiddenTile.Selector.Next
