import Rule30.LampStopBorrowToggleCode
import Rule30.LampStopBorrowTogglePair

/-! Neither instruction's continuation is selected from the incoming
bit. Each boundary consumes the same western material on both runs. -/
namespace Rule30.LampStop.Borrow.Toggle
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000

theorem Link.symm {a b c d : Word} (h : Link a b c d) : Link b a d c := by
  intro x y p q e i l
  exact (h y x q p (fun j u => (e _ u).symm) i l).symm

theorem Link.change {a b c d e f : Word}
    (h : Link a b c d) (r : e.code=a.code) (s : f.code=b.code) : Link e f c d := by
  intro x y p q g i l
  have t := h x y p q g i l
  rw [plant,plant,if_pos l,if_pos l] at t ⊢
  rwa [show e.clock=a.clock by funext j;rw [Word.clock,Word.clock,r],
       show f.clock=b.clock by funext j;rw [Word.clock,Word.clock,s]]

private theorem start_false (op : Bool) :
    Link (initial false) (initial true) (pulse op false 0) (pulse op true 0) := by
  cases op <;> exact Pair.link (by decide +kernel)

theorem start_link (s op : Bool) :
    Link (initial s) (initial (!s)) (pulse op s 0) (pulse op (!s) 0) := by
  cases s
  · exact start_false op
  exact (start_false op).symm

private theorem next_false (op : Bool) (i : Fin 4) (h : i.val<3) :
    Link (pulse op false i) (pulse op true i)
         (pulse op false (i+1)) (pulse op true (i+1)) := by
  have e : i=0 ∨ i=1 ∨ i=2 := by omega
  cases op <;> rcases e with rfl|rfl|rfl <;> exact Pair.link (by decide +kernel)

theorem within (s op : Bool) (i : Fin 4) (h : i.val<3) :
    Link (pulse op s i) (pulse op (!s) i)
         (pulse op s (i+1)) (pulse op (!s) (i+1)) := by
  cases s
  · exact next_false op i h
  exact (next_false op i h).symm

theorem between (s op nextOp : Bool) :
    Link (pulse op s 3) (pulse op (!s) 3)
         (pulse nextOp (s ^^ op) 0) (pulse nextOp (!(s ^^ op)) 0) := by
  apply (start_link (s ^^ op) nextOp).change (returns _ _)
  rw [returns,show ((!s) ^^ op)=(!(s ^^ op)) by cases s <;> cases op <;> rfl]

end Rule30.LampStop.Borrow.Toggle
