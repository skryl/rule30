import Rule30.DoubleLiveRoutePaths

/-!
Physical causality of a path check. During a clause the high bit
is the current conjunction unless a previous candidate won. Invert
the raw zero signal one tick after the chosen test boundary. The
remaining controls continue on the same physical tape.
-/
namespace Rule30.Two.Paths
open Ray (Table State)
open Feedback.Control
open Feedback.Control.Cross (Program eval cost compose add letter)
open Feedback.Wall (detector)
open Recurrent (toggle frame translate)

def location (w : Program) (d : Nat) : Int := 6*↑(Cross.distance w d)+72
def invert (r : Row) (u w : Program) (d : Nat) :=
  toggle (run r (546*cost u+1)) (location w d)

variable {r : Row} {u v w : Program} {d : Nat} {q : Letter} {l : Level}

theorem zero_flip (a : Cross.Ready r (letter q::w) l d)
    (f : low (eval (letter q::w) (l+2))=false) (t : Nat) :
    detector.fires (run (toggle (run (Cross.board r (letter q::w) d) 1)
      (location (letter q::w) d)) t) ↔
      t+1=13*Cross.distance (letter q::w) d+4 ∧ eval (letter q::w) (l+2)=0 := by
  have k : Cross.Ready (resume (branch r true)) w (act q (l+2)) d :=
    ⟨(Cross.first a.ready).feedback true,a.space.next⟩
  have g : toggle (run (Cross.board r (letter q::w) d) 1) (location (letter q::w) d)=
      Cross.board (branch r true) (letter q::w) d := by
    funext i
    unfold Cross.board Feedback.Wall.place location
    rw [branch,if_pos rfl,toggle,toggle,translate]
    split <;> split <;> first | rfl | omega
  have h : run (Cross.board (branch r true) (letter q::w) d) 545=
      Cross.board (resume (branch r true)) w d := by
    funext i
    unfold Cross.board Feedback.Wall.place Cross.distance resume
    rw [cost,Cross.old_time,translate]
    congr 1
    omega
  rw [Cross.eval,Cross.act_letter] at f ⊢
  rw [g]
  by_cases e : t<545
  · refine iff_of_false ((a.space.guarded (by rw [cost,Cross.old_time];omega)).edited
      a.ready.base (m:=1) (by rw [cost,Cross.old_time];omega) ?_) ?_
    · intro i l
      exact if_neg (by omega : i≠72)
    unfold Cross.distance
    rw [cost,Cross.old_time]
    omega
  rw [show t=545+(t-545) by omega,run_add,h,k.alarm f]
  unfold Cross.distance
  rw [cost,Cross.old_time]
  exact and_congr (by omega) Iff.rfl

theorem boundary (a : Cross.Ready r (u++v) l d)
    (head : ∃ q w, v=letter q::w)
    (f : low (eval v (eval u l+2))=false) :
    run (Cross.board r (u++v) d) (546*cost u+1) (location v d)=decide (eval u l=0) ∧
    ∀ t, detector.fires (run (invert (Cross.board r (u++v) d) u v d) t) ↔
      t+1=13*Cross.distance v d+4 ∧ eval v (eval u l+2)=0 := by
  obtain ⟨q,w,rfl⟩ := head
  obtain ⟨b,g⟩ := a.visit
  unfold invert
  rw [run_add,g]
  refine ⟨?_,zero_flip b f⟩
  unfold Cross.board Feedback.Wall.place location
  rw [translate,show 6*↑(Cross.distance (letter q::w) d)+72-6*↑(Cross.distance (letter q::w) d)=
    (72:Int) by omega]
  exact b.ready.read.2.2

end Rule30.Two.Paths
