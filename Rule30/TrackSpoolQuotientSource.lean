import Rule30.TrackSpoolQuotientProgram
import Rule30.TwoPrime
import Rule30.DoubleRelayBobbinUniversalDefs

/-!
Two uses of the same order. A prime-packed two-counter configuration
takes one instruction. At the entry to the fixed interpreter a copy
order covers a growing number of actual two-counter instructions.
-/
namespace Rule30.TrackSpool.Quotient
variable {Q : Type}

def halt (p : Two.Quotient.Program Q) (u : Two.Quotient.Order Q) (q : S) :=
  (p (label u q)).isNone

theorem stop (p : Two.Quotient.Program Q) (u : Two.Quotient.Order Q)
    (r : u.d<7) (w : Tape) :
    halt p u (finished u.d w)=true ↔ Two.Quotient.done p (u.eval (w.count true)) := by
  rw [←order u r]
  simp [halt,Two.Quotient.done]

namespace Prime

/-- Include an identity order on an already halted source. -/
def instruction (p : Q → Two.Instr Q) (i : Q) :=
  (Two.Prime.program p i).getD ⟨0,0,i,i⟩

theorem small (p : Q → Two.Instr Q) (i : Q) : (instruction p i).d<7 := by
  unfold instruction Two.Prime.program
  cases p i <;> simp [Two.Prime.translate]

theorem next (p : Q → Two.Instr Q) (c : Two.Config Q) :
    (instruction p c.pc).eval (Two.Prime.pack c.x c.y)=Two.Prime.encode (Two.step p c) := by
  rw [←Two.Prime.action]
  simp only [instruction,Two.Quotient.next,Two.Prime.encode]
  cases Two.Prime.program p c.pc with
  | none => simp [Two.Quotient.Order.eval,Two.Quotient.Order.accept]
  | some u => rfl

theorem exact_step (p : Q → Two.Instr Q) (c : Two.Config Q) (w : Tape)
    (h : w.count true=Two.Prime.pack c.x c.y) :
    let u := instruction p c.pc
    (label u (finished u.d w),(output u.d u.a w).count true)=Two.Prime.encode (Two.step p c) ∧
    (halt (Two.Prime.program p) u (finished u.d w)=true ↔ Two.stopped p (Two.step p c)) := by
  dsimp only
  rw [order _ (small p c.pc),stop _ _ (small p c.pc),h,next,Two.Prime.legal]
  exact ⟨rfl,Iff.rfl⟩

end Prime

namespace Copy
open DoubleRelay.Bobbin.Universal

def order : Two.Quotient.Order Stage := ⟨6,14,.copy,.restore⟩

/-- The copy order at entry seven-divides X, multiplying the quotient
by fifteen, or leaves X intact and enters restore. -/
theorem action (w : Tape) :
    let n := w.count true
    let c := (⟨entry,n,0⟩ : Two.Config (Fin DoubleRelay.Bobbin.Universal.size))
    n+2≤order.cost n ∧
      iterateSource (Two.step program) c (order.cost n)=
        Two.Quotient.initial alphabet interpreter
          (label order (finished 6 w),(output 6 14 w).count true) := by
  exact ⟨long order _,command alphabet interpreter .copy order rfl (by decide) w⟩

theorem progress (w : Tape) :
    (finished 6 w=0 ↔ w.count true%7=0) ∧
    (output 6 14 w).count true=
      if w.count true%7=0 then 15*(w.count true/7) else w.count true := by
  obtain ⟨a,b⟩ := control (d:=6) (by decide) w
  have c := congrArg Prod.snd (Quotient.order order (by decide) w)
  simp only [Two.Quotient.Order.eval,Two.Quotient.Order.accept,order] at c
  change (branch 6 w=if w.count true%7=0 then 0 else 7) at a
  rw [b,a]
  by_cases k : w.count true%7=0
  · simp [k] at c ⊢
    exact c
  simp [k,show (7:S)≠0 by decide] at c ⊢
  exact c

end Copy
end Rule30.TrackSpool.Quotient
