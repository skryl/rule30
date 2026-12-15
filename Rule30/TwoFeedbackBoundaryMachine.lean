import Rule30.TwoFeedbackBoundaryCode

/-!
For Y at most three use any transfer in the 60-map library. Otherwise
decrement Y once. The ordinary source implements the latter by four
successful DECY instructions followed by three INCY instructions.
Both starting counters are unrestricted.
-/
namespace Rule30.Two.Feedback.Control.Boundary
open Recurrent Recurrent.Line Wall

variable {Q : Type} (p : Schedule Q)

def source (q : Q) (x y : Nat) : Config (PC Q) := ⟨.test q,x,y⟩

def exit (q : Q) (i : Level) : PC Q := if p.accept q i then .stop else .sink

def program : PC Q → Instr (PC Q)
  | .test q => .decX (.scan q 0) (.check q 0)
  | .scan q i =>
    .decY (if i=3 then .fill (p.next q) 2 else .scan q (i+1)) (target (p.next q) (p.transfer q i))
  | .fill q k => .incY (target q k)
  | .check q i => .decY (if i=3 then exit p q i else .check q (i+1)) (exit p q i)
  | .stop => .halt
  | .sink => .decY .sink .sink

def update (q : Q) (y : Nat) := if y≤3 then (p.transfer q (cap y)).val else y-1

def accepts (q : Q) (y : Nat) : Nat → Bool
  | 0 => p.accept q (cap y)
  | x+1 => accepts (p.next q) (update p q y) x

theorem balance (q : Q) {h : Nat} {l : Level} (a : legal h l) :
    update p q (value h l)=value (h-1) (send p q h l) := by
  rw [update,(cap_value a).1]
  cases h with
  | zero => simp [value,send,show l.val≤3 by omega]
  | succ h =>
    obtain rfl := a.resolve_left (by omega)
    rw [(transfer p q a).2 (by omega)]
    unfold value
    split <;> omega

theorem agrees (q : Q) {h : Nat} {l : Level} (a : legal h l) (x : Nat) :
    result p q h l x=accepts p q (value h l) x := by
  induction x generalizing q h l with
  | zero =>
    rw [result,accepts,(cap_value a).1]
    split
    · rfl
    obtain rfl := a.resolve_left (by assumption)
    rfl
  | succ x ih => rw [result,accepts,balance p q a,ih _ (transfer p q a).1]

theorem alarm {r : Row} {q : Q} {x h d : Nat} {l : Level}
    (a : Live r (trace p q x h) l d) (t : Nat) :
    detector.fires (run (board r (trace p q x h) d) t) ↔
      t=13*distance (trace p q x h) d+4 ∧ result p q h l x=true := by
  have u : low (eval (trace p q x h) l)=false := by rw [output,(read_bits _ _).1]
  have e : ∀ b : Bool, pair false (!b)=0 ↔ b=true := by decide
  rw [a.alarm u,output,e]

theorem quiet {r : Row} {q : Q} {x h d t : Nat} {l : Level}
    (a : Live r (trace p q x h) l d) (b : t≤546*(trace p q x h).length) :
    ¬detector.fires (run (board r (trace p q x h) d) t) := by
  rw [alarm p a,distance]
  omega

theorem transition {r : Row} {q : Q} {x h d : Nat} {l : Level}
    (a : Live r (trace p q (x+1) h) l d) :
    Live (frame r (42*(code p q h).length)) (trace p (p.next q) x (h-1)) (send p q h l) d ∧
    run (board r (trace p q (x+1) h) d) (546*(code p q h).length)=
      board (frame r (42*(code p q h).length)) (trace p (p.next q) x (h-1)) d := by
  rw [trace] at a ⊢
  have u := a.visit
  rw [(code_ok _ _ _ _).2.2] at u
  exact u

inductive View : Config (PC Q) → Row → Prop where
  | launch {r q x h l d} (a : Live r (trace p q x h) l d) (b : legal h l) :
      View (source q x (value h l)) (board r (trace p q x h) d)
  | scan {r q x h l d} {i : Level} (a : Live r (trace p q (x+1) h) l d)
      (b : legal h l) (e : i.val≤l.val) :
      View ⟨.scan q i,x,value h l-i.val⟩ (run (board r (trace p q (x+1) h) d) (1+i.val))
  | fill {r q x h l d i} (a : Live r (trace p q (x+1) h) l d) (b : legal h l)
      (e : i<(send p q h l).val) :
      View ⟨.fill (p.next q) ⟨(send p q h l).val-i-1,by omega⟩,x,h-1+i⟩
        (run (board r (trace p q (x+1) h) d) (2+l.val+i))
  | check {r q h l d} {i : Level} (a : Live r (trace p q 0 h) l d)
      (b : legal h l) (e : i.val≤l.val) :
      View ⟨.check q i,0,value h l-i.val⟩ (run (board r (trace p q 0 h) d) (1+i.val))
  | stop {r q h l d} (a : Live r (trace p q 0 h) l d) (b : legal h l) (e : p.accept q l=true) :
      View ⟨.stop,0,h-1⟩ (run (board r (trace p q 0 h) d) (2+l.val))
  | sink {u y} (a : ∀ t, ¬detector.fires (run u t)) : View ⟨.sink,0,y⟩ u

end Rule30.Two.Feedback.Control.Boundary
