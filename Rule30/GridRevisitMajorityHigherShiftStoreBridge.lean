import Rule30.GridRevisitMajorityHigherShiftStoreAttach

/-!
Move the active pair to a more eastern ray with an arbitrary
continuation. The intermediate strip determines an initial part
of the diagonal. Its other end admits the desired remaining tape
after exactly half the strip width in ordinary ticks.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
open Diagonal (Digit Tape undo turn inverse)
open Diagonal.Packets (readAt recover inward recover_read)
open LampStop.Borrow (Reads finish)
open Word (Line)
set_option maxHeartbeats 1200000
set_option Elab.async false

def prepend (q : List Digit) (f : Tape) : Tape := fun i=>
  if h : i<q.length then q[i] else f (i-q.length)

def Supply (x : Row) (p : Int) (v : List Digit) (f : Tape) :=
  readAt x (p-1)=prepend v f

variable {x : Row} {p : Int} {v : List Digit} {f a c : Tape} {d : Digit} {m : Nat}

theorem Supply.first (h : Supply x p v f) : Reads x (p-1) 0 v := by
  intro i e
  rw [Nat.zero_add,h,prepend,dif_pos e]

theorem Supply.later (h : Supply x p v f) :
    readAt (run x v.length) (p-↑v.length-1)=f := by
  funext i
  rw [show p-↑v.length-1=p-1-↑v.length by omega,LampStop.Borrow.later,h,prepend,
    dif_neg (by omega),Nat.add_sub_cancel_left]

theorem Supply.pass (h : Supply x p v f) (e : (x p,x (p+1))=d) :
    Line (run x v.length) (p-↑v.length) (LampStop.Borrow.finish d v) f := by
  refine ⟨?_,h.later⟩
  have z := LampStop.Borrow.finish_read h.first (show readAt x (p+1) 0=d by
    simpa [readAt,run] using e)
  rw [readAt,show p+1-↑v.length-1=p-↑v.length by omega,show p+1-↑v.length=p-↑v.length+1 by omega] at z
  exact z

theorem recover_tail (a : Tape) (n : Nat) : recover (inward a) n=recover a (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [recover,ih];rfl

theorem reconnect (h : ∀j<m,a j=c j) (e : recover a m=recover c m) : a=c := by
  induction m generalizing a c with
  | zero => exact e
  | succ m ih =>
    have g : inward a=inward c := by
      apply ih
      · intro j l
        rw [inward,inward,Diagonal.Sections.drop,Diagonal.Sections.drop,Nat.add_comm 1,undo,undo,
          h j (by omega),h (j+1) (by omega)]
      rw [recover_tail,recover_tail,e]
    have d : undo a=undo c := by
      funext i
      cases i with
      | zero => rw [undo,undo,h 0 (by omega)]
      | succ i =>
        have f := congrFun g i
        rw [inward,inward,Diagonal.Sections.drop,Diagonal.Sections.drop,Nat.add_comm] at f
        exact f
    exact (inverse a).2.symm.trans ((congrArg turn d).trans (inverse c).2)

def across (v : List Digit) (f : Tape) := recover (prepend v f) v.length

theorem hand (h : Reads x (p+2*↑v.length-1) 0 v)
    (e : readAt x (p-1)=across v f) :
    Supply x (p+2*↑v.length) v f := by
  apply reconnect (m:=v.length)
  · intro j l
    rw [prepend,dif_pos l]
    simpa only [Nat.zero_add] using h _ l
  rw [recover_read,show p+2*↑v.length-1-2*↑v.length=p-1 by omega]
  exact e

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
