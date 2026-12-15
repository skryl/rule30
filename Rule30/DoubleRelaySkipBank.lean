import Rule30.DoubleRelaySkipTask

/-!
Each strip repeats the input literals with their binary weights.
No selector occurs in the strip constructor. The same strip
can be active or silent for its whole duration.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Skip
open Fixed (Bits)

def bank (u : Task) : Bits → Nat → List Task
  | [],_ => []
  | b::bs,j => List.replicate j (if b then u else .idle)++bank u bs (2*j)

inductive Many (u : Task) : Nat → List Task → Prop where
  | nil : Many u 0 []
  | idle {n p} (a : Many u n p) : Many u n (.idle::p)
  | more {n p} (a : Many u n p) : Many u (n+1) (u::p)

variable {ps vs : List Task} {u : Task} {n k : Nat}

theorem Many.join (h : Many u n ps) (e : Many u k vs) : Many u (n+k) (ps++vs) := by
  induction h with
  | nil => simpa using e
  | idle _ ih => exact .idle ih
  | more _ ih => rw [Nat.succ_add];exact .more ih

theorem Many.repeat (u : Task) (b : Bool) (j : Nat) :
    Many u (if b then j else 0) (List.replicate j (if b then u else .idle)) := by
  induction j with
  | zero => cases b <;> exact .nil
  | succ j ih =>
    cases b
    · exact .idle ih
    exact .more ih

theorem many (u : Task) (bs : Bits) (j : Nat) : Many u (value bs*j) (bank u bs j) := by
  induction bs generalizing j with
  | nil => rw [value,Nat.zero_mul];exact .nil
  | cons b bs ih =>
    rw [Blocks.radix,bank]
    exact (Many.repeat u b j).join (ih _)

variable {s z t : Config} {q r : Bool}

theorem strip (u : Task) (bs : Bits) : Many u (value bs) (bank u bs 1) := by
  simpa using many u bs 1

theorem Stage.step (h : Run s (u.emit q) t) (a : Stage t (u.act q) ps z r) :
    Stage s q (u::ps) z r := ⟨h.join a.move,a.update⟩

theorem Stage.idle (a : Stage s q ps z r) : Stage s q (.idle::ps) z r := ⟨a.move,a.update⟩

theorem Stage.bare (s : Config) (q : Bool) : Stage s q [] s q := ⟨.nil _,rfl⟩

theorem Many.silent (h : Many u n ps) (e : u.emit q=[]) (f : u.act q=q) (s : Config) :
    Stage s q ps s q := by
  induction h with
  | nil => exact .bare _ _
  | idle _ ih => exact ih.idle
  | more _ ih =>
    exact .step (by rw [e];exact .nil _) (by rw [f];exact ih)

theorem Many.turn (h : Many .turn n ps) (q : Bool) (y : Nat) :
    Stage (test q n y) q ps (test (Layout.flip q n) 0 y) (Layout.flip q n) := by
  induction h generalizing q with
  | nil => exact .bare _ _
  | idle _ ih => exact (ih _).idle
  | @more n p _ ih =>
    rw [Clock.alternate]
    exact .step (Skip.turn n y q) (ih (!q))

theorem Many.collect (h : Many .debit n ps) (a y : Nat) :
    Stage (charge false a (y+2*n)) false ps (charge false (a+n) y) false := by
  induction h generalizing a with
  | nil => rw [Nat.mul_zero];exact .bare _ _
  | idle _ ih => exact (ih _).idle
  | @more n p _ ih =>
    rw [show y+2*(n+1)=y+2*n+2 by omega,show a+(n+1)=a+1+n by omega]
    exact .step (debit a (y+2*n)) (ih (a+1))

theorem Many.preCollect (h : Many .preDebit n ps) (a y : Nat) :
    Stage (charge true a (y+2*n)) true ps (charge true (a+n) y) true := by
  induction h generalizing a with
  | nil => rw [Nat.mul_zero];exact .bare _ _
  | idle _ ih => exact (ih _).idle
  | @more n p _ ih =>
    rw [show y+2*(n+1)=y+2*n+2 by omega,show a+(n+1)=a+1+n by omega]
    exact .step (preDebit a (y+2*n)) (ih (a+1))

theorem Many.returnY (h : Many .preCredit n ps) (y : Nat) :
    Stage (pay false n y) true ps (pay false 0 (y+n)) true := by
  induction h generalizing y with
  | nil => exact .bare _ _
  | idle _ ih => exact (ih _).idle
  | @more n p _ ih =>
    rw [show y+(n+1)=y+1+n by omega]
    exact .step (preCredit n y) (ih (y+1))

theorem Many.pairs {b : Bool} (h : Many (.pair b) n ps) (a y : Nat) :
    Stage (pay b (a+2*n) y) b ps (pay b a (y+rate b*n)) b := by
  induction h generalizing y with
  | nil => rw [Nat.mul_zero,Nat.mul_zero];exact .bare _ _
  | idle _ ih => exact (ih _).idle
  | @more n p _ ih =>
    rw [show a+2*(n+1)=a+2*n+2 by omega,Nat.mul_succ (rate b),
      show y+(rate b*n+rate b)=y+rate b+rate b*n by omega]
    exact .step (credit (a+2*n) y b) (ih (y+rate b))

end Rule30.Two.Feedback.Five.Watch.Fold.Skip
