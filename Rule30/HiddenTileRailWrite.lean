import Rule30.HiddenTileRailTravel

/-! A separate intervention at the actual moving bit converts a
delayed pulse to an ordinary early pulse. The rail to the west
still has exactly its normal phase when the next bit is read. -/
namespace Rule30.HiddenTile.Rail
open Pace Pace.Piece
open Ruler (frame)

variable {x : Row} {j : Int} {t : Nat} {b : Bool}

theorem Field.set (q : Field x j 0) : Field (setHigh x j) j 0 := by
  intro i l
  rw [setHigh,Register.set,if_neg (by omega),q _ l]

theorem setEntry (p : State x j false) : (book 0).On (setHigh x j) (j-78) := by
  have q : late.On x j := p.2
  obtain ⟨i,h,w⟩ := q
  obtain ⟨l,z,u⟩ := enter ⟨i,h⟩
  dsimp only at l z u
  refine ⟨i,l,?_⟩
  rw [z,u]
  apply join (small:=show body middle 0<2^78 by decide)
  · exact p.1.set.last
  intro k hk
  rw [setHigh,Register.set,Nat.testBit_or,Nat.testBit_two_pow]
  by_cases e : k=11
  · rw [e,if_pos (by omega)]
    simp
  rw [if_neg (by omega),w _ hk,decide_eq_false (by omega)]
  simp

theorem setHistory (p : State x j false) (l : t≤68) :
    (book t).On (frame (setHigh x j) t) (j-78) := by
  induction t with
  | zero => rw [Ruler.origin];exact setEntry p
  | succ t ih =>
    obtain ⟨i,h,q⟩ := ih (by omega)
    have z := List.all_eq_true.mp (Rail.checked ⟨t,l⟩) i (List.mem_range.mpr h)
    rw [Book.test,Bool.and_eq_true] at z
    exact Book.sound z.2 q

theorem setPair (p : State x j false) (l : t<68) :
    Strip (frame (setHigh x j) t) (j-78) 2 (Buffer.idlePair t) := by
  obtain ⟨i,h,q⟩ := setHistory p (t:=t) (by omega)
  have z := List.all_eq_true.mp (Rail.checked ⟨t,l⟩) i (List.mem_range.mpr h)
  rw [Book.test,Bool.and_eq_true,decide_eq_true_eq] at z
  exact q.trim z.1.1 z.1.2

theorem State.raise (p : State x j b) : State (run (setHigh x j) 68) (j-10) true := by
  cases b
  · exact atEnd (p.1.set.cut.hold (fun _ l => setPair p l)) (setHistory p (t:=68) (by decide))
  have f : setHigh x j=x := by
    funext i
    rw [setHigh,Register.set]
    split
    · rename_i l
      rw [l,p.bit]
    rfl
  rw [f];exact p.next

theorem State.permanent (p : State x j b) (m : Nat) :
    run (setHigh x j) (68*m) (j+11-10*↑m)=true := by
  cases m with
  | zero => simp [setHigh,Register.set,run]
  | succ m =>
    rw [show 68*(m+1)=68+68*m by omega,run_add,
      show j+11-10*↑(m+1)=j-10+11-10*↑m by omega]
    exact p.raise.read m

end Rule30.HiddenTile.Rail
