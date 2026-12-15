import Rule30.TwoFeedbackTape

/-!
A loop in the ordinary two-counter language. Every iteration uses the
same clock phase. X counts the remaining iterations. Y decrements
while positive, then repeatedly takes both choices, jumping to INC
on zero. A rewritten zero flag reverses every subsequent low bit.
-/
namespace Rule30.Two.Feedback
open Recurrent

inductive PC where
  | testX | testY | refill | stop
  deriving DecidableEq, Repr

def program : PC → Instr PC
  | .testX => .decX .testY .stop
  | .testY => .decY .testX .refill
  | .refill => .incY .testX
  | .stop => .halt

def amount (h : Nat) (b : Bool) := h+b.toNat
def action (y : Nat) := if y=0 then 1 else y-1

def source (x y : Nat) : Config PC := ⟨.testX,x,y⟩

theorem one_lap (x y : Nat) :
    iterateSource (Two.step program) (source (x+1) y) (if y=0 then 3 else 2)=
      source x (action y) := by
  cases y <;> rfl

theorem balance (h : Nat) (b : Bool) :
    let z := decide (h=0)
    zero z b=decide (amount h b=0) ∧
    amount (h-1) (residual z b)=amount h b-1 ∧
    amount (h-1) (written z b false)=action (amount h b) := by
  cases h <;> cases b <;> simp [amount,action,written,residual,zero,Bool.toNat] <;> omega

theorem reverses (z b e : Bool) : written z (!b) e=(!written z b e) ∧
    written z b (!e)=(!written z b e) := by decide +revert

variable {r : Row} {x h : Nat} {b : Bool}

/-- On either branch all future symbols and the complete 102-cell
register packet are available again, at the same clock phase. -/
theorem Ready.feedback (a : Ready r (x+1) h b) (e : Bool) :
    Ready (resume (branch r e)) x (h-1) (written (decide (h=0)) b e) :=
  return_control a.setup e

theorem Ready.next (a : Ready r (x+1) h b) :
    Ready (frame r 40) x (h-1) (written (decide (h=0)) b false) := by
  rw [← ordinary]
  exact a.feedback false

/-- Physical wires at the test, decision and next control. -/
theorem Ready.decision (a : Ready r (x+1) h b) (e : Bool) :
    run r 98 25=decide (amount h b=0) ∧
    amount (h-1) (branch r e 33)=amount h b-1 ∧
    resume (branch r e) 82=(branch r e 33 ^^ branch r e 25) ∧
    (resume (branch r e) (-1)=decide (x≠0)) := by
  obtain ⟨z,w⟩ := wires a.setup e
  have g := (a.feedback e).test
  rw [w,z,g.2.2.1]
  exact ⟨(taps a.setup).1.trans (balance h b).1,(balance h b).2.1,rfl,g.1⟩

def change (r : Row) (ticks shift : Nat) : Row := fun i => run r ticks (i-↑shift)

/-- Each DECJZ and each INC has a distinct physical time. -/
inductive View : Config PC → Row → Prop where
  | launch {r x h b} (a : Ready r x h b) : View (source x (amount h b)) r
  | test {r x h b} (a : Ready r (x+1) h b) :
      View ⟨.testY,x,amount h b⟩ (run r 1)
  | refill {r x} (a : Ready r (x+1) 0 false) : View ⟨.refill,x,0⟩ (run r 98)
  | stop {r h b} (a : Ready r 0 h b) : View ⟨.stop,0,amount h b⟩ (run r 1)

private theorem resume_after (r : Row) (t u : Nat) (e : t+u=520) :
    change (run r t) u 240=frame r 40 := by
  funext i
  rw [change,← run_add,e]
  rfl

theorem View.step {c : Config PC} (v : View c r) (ok : ¬stopped program c) :
    ∃ t d : Nat, 0<t ∧ t≤519 ∧ (d=0 ∨ d=240) ∧
      View (Two.step program c) (change r t d) := by
  cases v with
  | @launch r x h b a =>
    refine ⟨1,0,by decide,by decide,Or.inl rfl,?_⟩
    have e : change r 1 0=run r 1 := by funext i;simp [change]
    rw [e]
    cases x with
    | zero => exact .stop a
    | succ x =>
      simp only [Two.step,source,program,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      exact .test a
  | @test r x h b a =>
    simp only [Two.step,program]
    by_cases z : amount h b=0
    · rw [if_pos z,z]
      have l : h=0 ∧ b=false := by cases b <;> simp [amount] at * <;> omega
      obtain ⟨rfl,rfl⟩ := l
      refine ⟨97,0,by decide,by decide,Or.inl rfl,?_⟩
      have e : change (run r 1) 97 0=run r 98 := by
        funext i
        rw [change,← run_add,Int.natCast_zero,Int.sub_zero]
      rw [e]
      exact .refill a
    rw [if_neg z]
    refine ⟨519,240,by decide,by decide,Or.inr rfl,?_⟩
    have l := (balance h b).2.2
    rw [action,if_neg z] at l
    rw [resume_after _ _ _ (by decide),← l]
    exact .launch a.next
  | @refill r x a =>
    refine ⟨422,240,by decide,by decide,Or.inr rfl,?_⟩
    rw [resume_after _ _ _ (by decide)]
    exact .launch a.next
  | stop _ => exact False.elim (ok rfl)

def follow (y : Nat) : Nat → Nat
  | 0 => y
  | k+1 => follow (action y) k

theorem Ready.repeated (a : Ready r x h b) (n : Nat) (l : n≤x) :
    ∃ u : Bool, Ready (rounds r n) (x-n) (h-n) u ∧
      amount (h-n) u=follow (amount h b) n := by
  induction n generalizing r x h b with
  | zero => rw [rounds_zero];exact ⟨b,a,rfl⟩
  | succ n ih =>
    cases x with
    | zero => omega
    | succ x =>
      obtain ⟨u,p,v⟩ := ih a.next (by omega)
      rw [rounds_succ,Nat.succ_sub_succ,show h-(n+1)=h-1-n by omega,follow]
      rw [(balance h b).2.2] at v
      exact ⟨u,p,v⟩

/-- A single zero-output change remains visible at all later
register reads, including the terminal one. -/
theorem Ready.persistent (a : Ready r (x+1) h b) (n : Nat) (l : n≤x) :
    ∃ u, Ready (rounds (resume (branch r false)) n) (x-n) (h-1-n) u ∧
      Ready (rounds (resume (branch r true)) n) (x-n) (h-1-n) (!u) := by
  have together {v w : Row} {j k : Nat} {d : Bool} (f : Ready v j k d)
      (g : Ready w j k (!d)) (i : Nat) (e : i≤j) :
      ∃ u, Ready (rounds v i) (j-i) (k-i) u ∧ Ready (rounds w i) (j-i) (k-i) (!u) := by
    induction i generalizing v w j k d with
    | zero => rw [rounds_zero,rounds_zero];exact ⟨d,f,g⟩
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j =>
        have z := g.next
        rw [(reverses _ _ _).1] at z
        rw [rounds_succ,rounds_succ,Nat.succ_sub_succ,show k-(i+1)=k-1-i by omega]
        exact ih f.next z (by omega)
  apply together (a.feedback false) _ _ l
  rw [← (reverses _ _ _).2]
  exact a.feedback true

end Rule30.Two.Feedback
