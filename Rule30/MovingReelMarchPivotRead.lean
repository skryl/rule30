import Rule30.MovingReelMarchPivotStep

/-!
How a bit of the arriving packet becomes part of the command.
The cells west of the arm have the same values on both branches.
-/
namespace Rule30.MovingReel.March.Pivot
open Echo (Has route Agree)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)

def head (p : Row) (d : Bool) := route (orders d) p

def pad (p : Row) : Row := fun j=>
  if -21≤j then runway.testBit (j+21).toNat else p (j+21)

def load (p : Row) := pad (Ray.line ray (view (head p false) (-13)))
def sense (z : Row) := view (run z 24) 16
def set (z : Row) (d : Bool) : Row := fun j=>if j= -1 then d else z j

variable {b x y : Bool} {z p : Row}

theorem common (p : Row) (d : Bool) (j : Int) (l : j< -1) :
    head p d j=head p false j := by
  let r := route (Triple.passes 4) p
  have e (i : Nat) : Echo.pair (command d) r i=Echo.pair (command false) r i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Echo.back,Echo.back,ih]
  change Echo.field (command d) r j=Echo.field (command false) r j
  rw [Echo.field,Echo.field]
  split
  · have h : ∀k : Fin 12,(command d).arm.testBit k.val=(command false).arm.testBit k.val := by
      cases d <;> decide +kernel
    exact h ⟨(j+13).toNat,by omega⟩
  rw [e]

theorem top (p : Row) (d : Bool) : head p d (-1)=d := by cases d <;> rfl

theorem crossing (w : Echo.West z (load p)) (h : Has z (wide b x y)) :
    Echo.West (view (run z 24) 3) (view (head p false) (-13)) ∧
    Has (view (run z 24) 3) (packet b x y) := by
  have e : Echo.West (view z (-21)) (Ray.line ray (view (head p false) (-13))) := by
    intro j l
    rw [view,w _ (by omega),load,pad,if_neg (by omega),show (-21:Int)+j+21=j by omega]
  have a : word (view z (-21)) 0 21=runway := by
    rw [Center.words_equal (y:=fun j=>runway.testBit j.toNat) (b:=0)
      (fun i l=>by rw [view,w _ (by omega),load,pad,if_pos (by omega),
        show (-21:Int)+(0+↑i)+21=0+↑i by omega])]
    decide +kernel
  have g : Has (view z (-21)) (before b x y) := by
    change word (view z (-21)) 0 (21+(wide b x y).width)=runway+2^21*(wide b x y).value
    rw [joined,a,Center.words_equal (y:=z) (b:=0)
      (fun i _=>by rw [view,show (-21:Int)+(0+↑(21:Nat)+↑i)=0+↑i by omega])]
    rw [show word z 0 (wide b x y).width=(wide b x y).value from h]
  have r := Ray.cross (shared b x y) e g
  rw [show Ray.after (view z (-21)) ray=view (run z 24) 3 by
    funext j
    rw [Ray.after,view_run,view,view,view]
    change run z 24 ((-21:Int)+(24-0+j))=run z 24 (3+j)
    rw [show (-21:Int)+(24-0+j)=3+j by omega]] at r
  exact r

theorem decoding (w : Echo.West z (load p)) (h : Has z (wide b x y)) :
    Echo.West (sense z) (head p (!(key b x y))) ∧ Has (sense z) (payload b x y) := by
  obtain ⟨e,g⟩ := crossing w h
  let u := payload b x y
  let d := !(key b x y)
  let r := view (run z 24) 3
  have f : word r 0 (13+u.width)=(command d).arm+2^13*u.value := g
  have m := Center.Reverse.short r 0 13
  have a : (command d).arm<2^13 := by cases d <;> decide
  rw [joined] at f
  have t : word r 0 13=(command d).arm := by omega
  have s : word r (0+↑(13:Nat)) u.width=u.value := by omega
  refine ⟨?_,?_⟩
  · intro j l
    by_cases v : -13≤j
    · change sense z j=Echo.field (command d) (route (Triple.passes 4) p) j
      rw [Echo.field,if_pos v,←t,Center.word_bit _ _ (by omega)]
      unfold r
      rw [sense,view,view,show (3:Int)+(0+↑(j+13).toNat)=16+j by omega]
    have q := e (j+13) (by omega)
    rw [view,view,show (3:Int)+(j+13)=16+j by omega,
      show (-13:Int)+(j+13)=j by omega] at q
    rw [sense,view,q,common p (!(key b x y)) j (by omega)]
  change word (sense z) 0 u.width=u.value
  rw [Center.words_equal (y:=r) (b:=0+↑(13:Nat)) (fun i _=>by
    unfold r
    rw [sense,view,view,show (3:Int)+(0+↑(13:Nat)+↑i)=16+(0+↑i) by omega])]
  exact s

theorem trigger (w : Echo.West z (load p)) (h : Has z (wide b x y)) :
    sense z (-1)=(!(key b x y)) := by
  rw [(decoding w h).1 _ (by decide),top]

theorem returns (w : Echo.West z (load p)) (h : Has z (wide b x y)) :
    Echo.West (station (sense z) 5) p ∧
    Has (station (sense z) 5) (Duo.live (out b x y).1 (out b x y).2) := by
  have g := decoding w h
  have r := dispatch b x y (!(key b x y)) g.1 g.2
  rw [effect,if_neg (by cases key b x y <;> decide)] at r
  exact r

theorem diagnostic (w : Echo.West z (load p)) (h : Has z (wide b x y)) :
    Echo.West (station (set (sense z) (key b x y)) 5) p ∧
    Has (station (set (sense z) (key b x y)) 5) (Duo.live (other b x y).1 (other b x y).2) := by
  have g := decoding w h
  have e : Echo.West (set (sense z) (key b x y)) (head p (key b x y)) := by
    intro j l
    rw [set]
    split
    · subst j;exact (top _ _).symm
    rw [g.1 _ l,common _ _ _ (by omega),common _ (key b x y) _ (by omega)]
  have a : Has (set (sense z) (key b x y)) (payload b x y) := by
    rw [Has,Center.words_equal (y:=sense z) (b:=0)
      (fun i _=>by rw [set,if_neg (by omega)])]
    exact g.2
  have r := dispatch b x y (key b x y) e a
  rw [effect,if_pos rfl] at r
  exact r

end Rule30.MovingReel.March.Pivot
