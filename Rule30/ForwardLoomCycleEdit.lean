import Rule30.ForwardLoomCycleVisit

/-! Change only site two of the actual row four ticks before the
decision. The same physical continuation now has the opposite
phase, with all remaining raw frames still in place. -/
namespace Rule30.ForwardLoom.Cycle
open Seam Watched.Control

def edit (X : Row) := Recall.reverseAt X 1
def rerun (u v : Word) := edit (run (input (u++v)) (latchAt u))

theorem reload {o q : Bool} {x : Nat} (h : low (latched q) x) (v : Word)
    (a : arg v=true) :
    Answer (Recall.line (tail o true) (afterFrame o v) x) 2 (first q v) := by
  cases q
  · cases v with
    | nil => exact trip h _ _
    | cons c v =>
      have b : c=true := a
      subst c
      exact trip h _ _
  have st : Walk (latched true) (tail o true) (home (true ^^ (!o))) := renew o (q:=true) (c:=true) rfl
  have r := Walk.motion st (rhythmTail _ _) (n:=18) (sizeTail _ _) h (afterFrame o v)
  cases v with
  | nil => exact r.safe (resting _)
  | cons c v =>
    have b : c=true := a
    subst c
    exact r.advance (response (o:=!o) (q:=true) (st h).2 v) rfl

variable {u v : Word} {q : Bool} {n : Nat} (h : Prefix u q n) (a : arg v=true)
include h a

theorem contact :
    let X := run (input (u++v)) (latchAt u)
    east X=[false,q,false,true] ∧
    Offer (run X 4) q true ∧ Offer (run (rerun u v) 4) (!q) true ∧
    Answer X 2 (first q v) ∧ Answer (rerun u v) 2 (first (!q) v) := by
  obtain ⟨x,g,t⟩ := atLatch h v
  rw [a] at t g
  have d : latchAt u=2*(27*u.length+9) := by unfold latchAt Cycle.position;omega
  let o := odd u.length
  have l : low (latched q) x := g
  have j := toggle l
  let z := afterFrame o v
  dsimp only
  rw [rerun,d,t.eq,edit,Recall.line,Recall.change]
  exact ⟨activeValue l _,offer (o:=o) (q:=q) (c:=true) l z,
    offer (o:=o) (q:=!q) (c:=true) j z,reload (o:=o) l v a,reload (o:=o) j v a⟩

end Rule30.ForwardLoom.Cycle
