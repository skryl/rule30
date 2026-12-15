import Rule30.TwoFeedbackQuadEnd

/-! The four-state return, its exact stationary alarm and the one-site comparison. -/
namespace Rule30.Two.Feedback.Quad.Station
open Recurrent Recurrent.Line Wall

def cells (x h : Nat) := max x h+1

def distance (x h d : Nat) := 42*cells x h+d

def center (x h d : Nat) : Int := 6*↑(distance x h d)

def board (r : Row) (x h d : Nat) := place r (distance x h d)

def stage (r : Row) (x h d : Nat) (e : Bool) := board (Quad.branch r e) x h d

structure Live (r : Row) (x h : Nat) (l : Level) (d : Nat) : Prop where
  ready : Quad.Ready r (Line.clock d stripe) x h l
  space : Clear (letters x h) d

variable {r : Row} {x h d : Nat} {l : Level}

theorem distance_succ (x h d : Nat) : distance (x+1) h d=42+distance x (h-1) d := by
  unfold distance cells
  omega

private theorem guard (x h : Nat) (a : Clear (letters x h) d) :
    Guard.Clear (tape (letters x h) d) (42*cells x h) d := by
  rw [show cells x h=(letters x h).length from (size x h).symm]
  cases x with
  | zero =>
    cases h with
    | zero => exact Clear.guarded (q:=(true,false)) (qs:=[]) a
    | succ h => exact Clear.guarded (q:=(false,false)) (qs:=finish h) a
  | succ x => exact Clear.guarded (q:=(decide (h=0),true)) (qs:=letters x (h-1)) a

theorem Live.feedback (a : Live r (x+1) h l d) (e : Bool) :
    Live (Quad.resume (Quad.branch r e)) x (h-1) (out h l e) d :=
  ⟨a.ready.feedback e,Clear.tail (q:=(decide (h=0),true)) a.space⟩

theorem Live.next (a : Live r (x+1) h l d) : Live (frame r 42) x (h-1) (out h l false) d := by
  rw [← Quad.ordinary]
  exact a.feedback false

theorem Live.early (a : Live r x h l d) {t : Nat} (e : t≤546*cells x h) :
    ¬detector.fires (run (board r x h d) t) :=
  (guard x h a.space).silent a.ready.legal.base (by omega)

theorem Live.edited_early (a : Live r x h l d) {t : Nat}
    (e : t+201≤546*cells x h) (v : Bool) : ¬detector.fires (run (stage r x h d v) t) := by
  apply (guard x h a.space).edited a.ready.legal.base (m:=201) (by omega)
  intro i hi
  cases v
  · rfl
  exact if_neg (show i≠ -20 by omega)

theorem earlier (r : Row) (k : Nat) : run (place r (42+k)) 546=place (frame r 42) k := by
  funext i
  unfold place frame
  rw [translate]
  congr 1
  omega

theorem lap (r : Row) (x h d : Nat) :
    run (board r (x+1) h d) 546=board (frame r 42) x (h-1) d := by
  rw [board,distance_succ,earlier]
  rfl

theorem resume_row (r : Row) (x h d : Nat) (e : Bool) :
    run (stage r (x+1) h d e) 345=board (Quad.resume (Quad.branch r e)) x (h-1) d := by
  funext i
  unfold stage board place Quad.resume
  rw [distance_succ,translate]
  congr 1
  omega

private theorem finish_alarm (a : At r (tape (letters 0 h) d) (phase l))
    (p : Clear (letters 0 h) d) (t : Nat) :
    detector.fires (run (board r 0 h d) t) ↔ t=13*distance 0 h d+4 ∧ amount h l=0 := by
  induction h generalizing r l t with
  | zero =>
    by_cases z : t<546
    · exact iff_of_false ((guard 0 0 p).silent a.base (by unfold cells;omega))
        (by unfold distance cells;omega)
    have u : amount 0 l=0 ↔ l=0 := by
      rw [amount,Nat.zero_add]
      exact ⟨fun e => Fin.ext e,by intro e;subst l;rfl⟩
    have f := finish_step (z:=true) (l:=l) (y:=Line.clock d stripe) a
    rw [board,show distance 0 0 d=42+d by rfl,show t=546+(t-546) by omega,run_add,
      earlier,end_alarm f p.phase,u]
    exact and_congr (by omega) Iff.rfl
  | succ h ih =>
    by_cases z : t<546
    · exact iff_of_false ((guard 0 (h+1) p).silent a.base (by unfold cells;omega))
        (by unfold Quad.amount;omega)
    have u : run (board r 0 (h+1) d) 546=board (frame r 42) 0 h d := by
      rw [board,show distance 0 (h+1) d=42+distance 0 h d by unfold distance cells;omega,earlier]
      rfl
    have f : At (frame r 42) (tape (letters 0 h) d) (phase 1) :=
      finish_step (z:=false) (l:=l) (y:=tape (letters 0 h) d) a
    rw [show t=546+(t-546) by omega,run_add,u,ih f (Clear.tail (q:=(false,false)) p)]
    simp [Quad.amount]

theorem Live.alarm (a : Live r x h l d) (t : Nat) :
    detector.fires (run (board r x h d) t) ↔
      t=13*distance x h d+4 ∧ Quad.follow (Quad.amount h l) x=0 := by
  induction x generalizing r h l t with
  | zero => exact finish_alarm a.ready.legal a.space t
  | succ x ih =>
    by_cases z : t<546
    · exact iff_of_false (a.early (by unfold cells;omega)) (by rw [distance_succ];omega)
    rw [show t=546+(t-546) by omega,run_add,lap,ih a.next,(balance h l a.ready.valid).2.2.2.1,
      Quad.follow,distance_succ]
    exact and_congr (by omega) Iff.rfl

end Rule30.Two.Feedback.Quad.Station
