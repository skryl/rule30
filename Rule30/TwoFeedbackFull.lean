import Rule30.TwoFeedbackMarker

/-!
The unbounded pair uses the same 520-tick DECJZ / INC return as the
moving loop. The final inverter preserves the live bit through the
four extra turns of a clock suffix. A positive leftover high part
forces rejection at the end, independently of the low packet.
-/
namespace Rule30.Two.Feedback.Full
open Recurrent Recurrent.Line Wall

def cells (x h : Nat) := max x h+1

def distance (x h d : Nat) := Pad.width (cells x h) d

def center (x h d : Nat) : Int := 6*↑(distance x h d)

def board (r : Row) (x h d : Nat) := place r (distance x h d)

def stage (r : Row) (x h d : Nat) (e : Bool) := board (branch r e) x h d

structure Ready (r : Row) (x h : Nat) (b : Bool) (d : Nat) : Prop where
  legal : At r (line x h d) (packet b)
  space : Pad.Clear (letters x h) d
  phase : d%8=4

variable {r : Row} {x h d : Nat} {b : Bool}

theorem distance_succ (x h d : Nat) : distance (x+1) h d=40+distance x (h-1) d := by
  unfold distance Pad.width cells
  omega

theorem Ready.test (a : Ready r x h b d) :
    xZero r=decide (x=0) ∧ r (-13)=decide (h=0) ∧ r 82=b := by
  obtain ⟨p,q⟩ := unary a.legal.base (by have := a.space.1;omega)
  have v : (word (packet b)).testBit 82=b := by cases b <;> decide
  exact ⟨p,q,(a.legal.data 82 (by decide)).symm.trans v⟩

theorem Ready.base (a : Ready r (x+1) h b d) :
    Setup r (line x (h-1) d) (code (decide (h=0))) (!b) := a.legal

theorem Ready.feedback (a : Ready r (x+1) h b d) (e : Bool) :
    Ready (resume (branch r e)) x (h-1) (written (decide (h=0)) b e) d :=
  ⟨return_control a.base e,Pad.Clear.tail (q:=code (decide (h=0))) a.space,a.phase⟩

theorem Ready.next (a : Ready r (x+1) h b d) :
    Ready (frame r 40) x (h-1) (written (decide (h=0)) b false) d := by
  rw [← ordinary]
  exact a.feedback false

theorem Ready.decision (a : Ready r (x+1) h b d) (e : Bool) :
    run r 98 25=decide (amount h b=0) ∧
    amount (h-1) (branch r e 33)=amount h b-1 ∧
    resume (branch r e) 82=(branch r e 33 ^^ branch r e 25) := by
  obtain ⟨z,w⟩ := wires a.base e
  rw [w,z,(a.feedback e).test.2.2]
  exact ⟨(taps a.base).1.trans (balance h b).1,(balance h b).2.1,rfl⟩

theorem Ready.early (a : Ready r x h b d) {t : Nat} (e : t≤520*cells x h) :
    ¬detector.fires (run (board r x h d) t) := by
  unfold board distance
  rw [show cells x h=(letters x h).length from (size x h).symm]
  exact Pad.silent a.legal.base a.space (by rw [size];exact e)

theorem Ready.edited_early (a : Ready r x h b d) {t : Nat}
    (e : t+98≤520*cells x h) (v : Bool) : ¬detector.fires (run (stage r x h d v) t) := by
  unfold stage board distance
  rw [show cells x h=(letters x h).length from (size x h).symm]
  exact Pad.changed_silent a.legal.base a.space (by rw [size];exact e) v

theorem earlier (r : Row) (k : Nat) :
    run (place r (40+k)) 520=place (frame r 40) k := by
  funext i
  unfold place frame
  rw [translate]
  congr 1
  omega

theorem lap (r : Row) (x h d : Nat) :
    run (board r (x+1) h d) 520=board (frame r 40) x (h-1) d := by
  rw [board,distance_succ,earlier]
  rfl

theorem resume_row (r : Row) (x h d : Nat) (e : Bool) :
    run (stage r (x+1) h d e) 422=board (resume (branch r e)) x (h-1) d := by
  funext i
  unfold stage board place resume
  rw [distance_succ,translate]
  congr 1
  omega

private theorem clock_alarm (p : At r (Line.clock d stripe) (packet (!b))) (q : d%8=4)
    (t : Nat) : detector.fires (run (place r d) t) ↔ t=13*d+4 ∧ b=false := by
  by_cases e : t<13*d
  · exact iff_of_false (aligned p.base e) (by omega)
  have g : run (place r d) (13*d)=frame r d := by
    funext i
    unfold place frame
    rw [translate]
  have v := p.skip
  have u : Recurrent.advance (packet (!b)) d=packet b := by
    apply Fin.ext
    cases b
    · change (2+d)%8=6
      omega
    · change (6+d)%8=2
      omega
  rw [u] at v
  rw [show t=13*d+(t-13*d) by omega,run_add,g,exact_time v]
  exact and_congr (by omega) Iff.rfl

private theorem terminal (a : Ready r 0 0 b d) :
    At (frame r 40) (Line.clock d stripe) (packet (!b)) := by
  have p : Setup r (Line.clock d stripe) (code true) (!b) := a.legal
  have v := p.next
  have h : signal (choose (code true) (!b))=packet (!b) := by cases b <;> rfl
  rwa [h] at v

private theorem surplus (a : Ready r 0 (h+1) b d) :
    Ready (frame r 40) 0 h true d := by
  have p : Setup r (line 0 h d) (false,false) (!b) := a.legal
  have v := p.next
  have g : signal (choose (false,false) (!b))=packet true := by cases b <;> rfl
  rw [g] at v
  exact ⟨v,Pad.Clear.tail (q:=(false,false)) a.space,a.phase⟩

theorem Ready.check (a : Ready r 0 h b d) (t : Nat) :
    detector.fires (run (board r 0 h d) t) ↔ t=13*distance 0 h d+4 ∧ amount h b=0 := by
  induction h generalizing r b t with
  | zero =>
    by_cases l : t<520
    · exact iff_of_false (a.early (by unfold cells;omega)) (by unfold distance Pad.width cells;omega)
    have p : amount 0 b=0 ↔ b=false := by cases b <;> decide
    rw [board,show distance 0 0 d=40+d by rfl,show t=520+(t-520) by omega,run_add,
      earlier,clock_alarm (terminal a) a.phase,p]
    exact and_congr (by omega) Iff.rfl
  | succ h ih =>
    by_cases l : t<520
    · exact iff_of_false (a.early (by unfold cells;omega)) (by unfold amount;omega)
    have p : run (board r 0 (h+1) d) 520=board (frame r 40) 0 h d := by
      rw [board,show distance 0 (h+1) d=40+distance 0 h d by unfold distance Pad.width cells;omega,
        earlier]
      rfl
    rw [show t=520+(t-520) by omega,run_add,p,ih (surplus a)]
    unfold amount
    simp

theorem Ready.alarm (a : Ready r x h b d) (t : Nat) :
    detector.fires (run (board r x h d) t) ↔
      t=13*distance x h d+4 ∧ follow (amount h b) x=0 := by
  induction x generalizing r h b t with
  | zero => exact a.check t
  | succ x ih =>
    by_cases l : t<520
    · exact iff_of_false (a.early (by unfold cells;omega)) (by rw [distance_succ];omega)
    rw [show t=520+(t-520) by omega,run_add,lap,ih a.next,(balance h b).2.2,
      follow,distance_succ]
    exact and_congr (by omega) Iff.rfl

end Rule30.Two.Feedback.Full
