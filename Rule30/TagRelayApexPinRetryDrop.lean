import Rule30.TagRelayApexPinRetry
import Rule30.RecurrentWrite

/-! A single physical erasure of a high bit. Every tick after the
changed row follows ordinary Rule 30, including the failed check,
the retries and every later successful check. -/
namespace Rule30.TagRelay.Apex.Pin.Retry
open Serial (Edits)
open Recurrent (toggle)

def high (n : Nat) := 5*n+6
def miss (n : Nat) : Edits := fun j => if j=high n then some false else none
def lost (x : Row) (n : Nat) := toggle (run x (tick (high n))) 42512

variable {x : Row}

theorem genuine (g : Prepared x true) (n : Nat) :
    run x (tick (high n)) 42512=true := by
  have a := (train g n).1
  rw [block,if_pos rfl,flag,Prod.mk.injEq,Prod.mk.injEq] at a
  exact a.2.1

theorem single (x : Row) (n : Nat) (k : Int) :
    lost x n k≠run x (tick (high n)) k ↔ k=42512 := Recurrent.toggle_one _ _ _

theorem erased (g : Prepared x true) (n : Nat) :
    lost x n 42512=false := by
  rw [lost,toggle,if_pos rfl,genuine g]
  rfl

theorem earlier (x : Row) (n i : Nat) (l : i≤high n) :
    Serial.frame x (miss n) i=run x (541959*i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Serial.frame,ih (by omega),show miss n i=none from if_neg (by omega),
      Serial.untouched,←run_add,←run_add]
    congr 1

theorem loss (g : Prepared x true) (n : Nat) :
    Serial.applyAt (Serial.frame x (miss n) (high n)) (miss n (high n))=lost x n := by
  rw [earlier _ _ _ (Nat.le_refl _),show miss n (high n)=some false from if_pos rfl]
  funext j
  rw [Serial.applyAt,Option.getD_some,write,replace,lost,toggle,←run_add]
  by_cases h : j=42512
  · subst j
    rw [if_pos rfl,if_pos rfl,genuine g]
    rfl
  rw [if_neg h,if_neg h]
  rfl

/-- There are no further edits or injected commands after this change. -/
theorem onward (g : Prepared x true) (n k : Nat) :
    Serial.frame x (miss n) (high n+1+k)=run (lost x n) (101928+541959*k) := by
  induction k with
  | zero =>
    rw [Nat.add_zero,Serial.frame,loss g,Nat.mul_zero,Nat.add_zero]
  | succ k ih =>
    rw [←Nat.add_assoc,Serial.frame,ih,
        show miss n (high n+1+k)=none from if_neg (by omega),
        Serial.untouched,←run_add,←run_add]
    exact congrArg (run (lost x n)) (show 101928+541959*k+(440031+101928)=101928+541959*(k+1) by omega)

theorem following (g : Prepared x true) (n k : Nat) :
    run (lost x n) (541959*(k+1)) 42512=sent x (miss n) (high n+1+k) := by
  rw [sent,onward g,Serial.read,←run_add]
  congr 2 <;> omega

private theorem clear (n : Nat) : Erasures (miss n) := by
  intro i
  rw [miss]
  split <;> simp

private theorem begin (n : Nat) : miss n 0=none := by
  rw [miss,if_neg (by unfold high;omega)]

/-- The erased copy fails exactly once. The next copy and all its
successors pass. This is a raw cell on the post-erasure orbit. -/
theorem decision (g : Prepared x true) (n r : Nat) :
    run (lost x n) (541959*(5*r+3)) 42512=true ↔ r≠0 := by
  rw [following g n (5*r+2),show high n+1+(5*r+2)=5*(n+r+1)+4 by unfold high;omega]
  change passed x (miss n) (n+r+1)=true ↔ _
  rw [(after_loss g (clear n) (begin n) (n+r)).2]
  unfold miss high
  split <;> split <;> simp <;> omega

/-- The next 0110 packet, observed on the same column. -/
theorem next_packet (g : Prepared x true) (n r : Nat) :
    let column := fun i => run (lost x n) (541959*i) 42512
    (column (5*r+4),column (5*r+5),column (5*r+6),column (5*r+7))=flag := by
  have t := (after_loss g (clear n) (begin n) (n+r+1)).1
  dsimp only
  rw [following g n (5*r+3),following g n (5*r+4),
      following g n (5*r+5),following g n (5*r+6)]
  rw [show high n+1+(5*r+3)=5*(n+r+1+1) by unfold high;omega,
      show high n+1+(5*r+4)=5*(n+r+1+1)+1 by unfold high;omega,
      show high n+1+(5*r+5)=5*(n+r+1+1)+2 by unfold high;omega,
      show high n+1+(5*r+6)=5*(n+r+1+1)+3 by unfold high;omega]
  exact t

end Rule30.TagRelay.Apex.Pin.Retry
