import Rule30.LampStopBorrowPlate

/-! Serial actions and the unchanged suffix at any instruction boundary. -/
namespace Rule30.LampStop.Borrow
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
open Plate (cell)

def finish : Digit → List Digit → Digit
  | s,[] => s
  | s,h::v => finish (send h s) v

structure Port (x : Row) (j : Int) (g : Bool) (v : List Digit) : Prop where
  data : Reads x (j-1) 0 v
  live : readAt x (j+1) 0=(false,g)

variable {x y : Row} {j : Int} {g b : Bool} {u v : List Digit}

theorem first_part (r : Reads x (j-1) 0 (u++v)) : Reads x (j-1) 0 u := by
  intro i l
  rw [r i (by simp;omega),List.getElem_append_left l]

theorem safe_part (h : ∀ i,cell x j i=cell y j i)
    (a : Reads x (j-1) 0 v) : Reads y (j-1) 0 v := by
  have f (t : Nat) (i : Int) (l : i+t<j) : run y t i=run x t i := by
    apply light_cone
    intro k _ hi
    have e := h (j-1-k).toNat
    rw [cell,cell,show j-1-↑(j-1-k).toNat=k by omega] at e
    exact e.symm
  intro t l
  rw [←a t l,readAt,readAt,f _ _ (by omega),f _ _ (by omega)]

theorem finish_read {s : Digit}
    (r : Reads x (j-1) 0 v) (e : readAt x (j+1) 0=s) :
    readAt x (j+1) v.length=finish s v := by
  induction v generalizing s x j with
  | nil => exact e
  | cons d v ih =>
    have m : readAt (run x 1) (j-1+1) 0=send d s := by
      rw [show j-1+1=j+1-↑(1:Nat) by omega,later,localStep,e]
      exact congrArg (fun z => send z s) (r 0 (by simp))
    have f := ih (remainder (u:=[d]) (v:=v) r) m
    change readAt (run x 1) (j-1+1) v.length=_ at f
    rw [show j-1+1=j+1-↑(1:Nat) by omega,later,Nat.add_comm] at f
    exact f

theorem Port.load (j : Int) (x : Row) (g : Bool) (v : List Digit) :
    Port (setup j x (false,g) v) j g v :=
  ⟨operands _ _ _ _,ports _ _ _ _⟩

theorem Port.exact (a : Port x j g v) : x=setup j x (false,g) v :=
  installed a.data a.live

theorem Port.state (a : Port x j g v) : x (j+1)=g := by
  simpa [readAt,run] using congrArg Prod.snd a.live

theorem Port.write (a : Port x j g v) (d : Bool) : Port (put x (j+1) d) j d v := by
  refine ⟨safe_part ?_ a.data,?_⟩
  · intro i;rw [cell,cell,put,if_neg (by omega)]
  · have e : x j=false := by simpa [readAt,run] using congrArg Prod.fst a.live
    simp [readAt,run,put,e,show j≠j+1 by omega]

theorem Port.first (a : Port x j g (u++v)) : Port x j g u :=
  ⟨first_part a.data,a.live⟩

theorem Port.follow (a : Port x j g (u++v)) (f : finish (false,g) u=(false,b)) :
    Port (run x u.length) (j-u.length) b v := by
  refine ⟨remainder a.data,?_⟩
  rw [show j-↑u.length+1=j+1-↑u.length by omega,later,Nat.add_zero,
    finish_read a.first.data a.live,f]


theorem single_finish (g : Bool) (w : List Bool) :
    finish (false,g) (Single.program w)=(false,last g w) := by
  induction w generalizing g with
  | nil => rfl
  | cons q w ih =>
    obtain ⟨a,b,c⟩ := Single.step g q
    rw [Single.program,finish,a,finish,b,finish,c,ih,last]

theorem Port.subtract {w : List Bool} (a : Port x j g (Single.program w++v)) :
    Written x j 3 1 g w ∧ Port (run x (3*w.length)) (j-↑(3*w.length:Nat)) (last g w) v := by
  refine ⟨Single.report (Single.execute a.first.data a.live),?_⟩
  simpa only [Single.program_length] using a.follow (single_finish g w)

end Rule30.LampStop.Borrow
