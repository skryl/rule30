import Rule30.DrumLatchResult
import Rule30.PentaTernIsolation

/-! The untouched orbit starts in phase zero when b=false and obeys
Tern.Returns at every block. A single changed lamp reverses the
scheduled pin in the same round and in all future rounds. -/
namespace Rule30.DrumLatch
open Penta
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem display (x : Row) (k : Nat) (s : Digit) :
    Tern.holds x k s ↔ packet (stage x k) s := by
  have e (j : Nat) : Tern.frame x k (0+j)=stage x k (3+j) := by
    rw [Tern.frame,stage]
    congr 1
    omega
  unfold Tern.holds packet Packet.Has
  simp only [e]

theorem initial (n : Nat) (tail : Row) : Tern.holds (row n false tail) 0 0 := by
  rw [display,location]
  exact incoming (g:=0) (b:=false) (live n false tail).entrance.data

theorem allPins (n : Nat) (b : Bool) (tail : Row) (k : Nat) :
    Tern.pin (row n b tail) k=
      (if k%period n=lag n then state b (k/period n) else false) := by
  have a := (block n b tail k).1
  rw [tapAt] at a
  exact a

theorem returns (n : Nat) (b : Bool) (tail : Row) : Tern.Returns (row n b tail) := by
  intro k s u
  rw [display] at u
  have a := (block n b tail k).2 s u
  rw [lightAt,← rowStep,← display] at a
  rw [allPins]
  exact a

theorem feedback (n : Nat) (b : Bool) (tail : Row) (r k : Nat) (l : k≤n) :
    Tern.pin (row n b tail) (due n r)=Tern.lamp (row n b tail) (issue n r k) :=
  (delivery n b tail r).trans (emits n b tail r k l).symm

theorem persistent (n : Nat) (b : Bool) (tail : Row) (r k d : Nat) (l : k≤n) :
    let x := row n b tail
    run (Tern.invert x (issue n r k)) (39*due n (r+d)-(39*issue n r k+8))
      (site (due n (r+d)))=(!Tern.pin x (due n (r+d))) := by
  have u : Tern.pin (row n b tail) (due n (r+d))=state b (r+d) := delivery n b tail _
  exact (changed_delivery n b tail r k d l).trans (congrArg Bool.not u.symm)

theorem breaks (n : Nat) (b : Bool) (tail : Row) (r k : Nat) (l : k≤n) :
    ∃ m, 3*issue n r k<m ∧ m<3*due n r ∧ ¬Tern.Screen (row n b tail) m := by
  let x := row n b tail
  have u : Tern.Revision x (issue n r k) (Tern.invert x (issue n r k)) := by
    intro i hi
    rw [Tern.invert,Recurrent.toggle,if_neg (by omega)]
  apply Tern.necessary (earlier n r k l) u
  have e := persistent n b tail r k 0 l
  change run (Tern.invert x (issue n r k)) _ (site (due n r))≠Tern.pin x (due n r)
  change run (Tern.invert x (issue n r k)) _ (site (due n r))=(!Tern.pin x (due n r)) at e
  rw [Nat.add_zero] at e
  rw [e]
  cases Tern.pin x (due n r) <;> decide

end Rule30.DrumLatch
