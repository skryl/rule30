import Rule30.CouplerStripeSelectBankLatchHistory
import Rule30.CouplerStripeSelectBankLatchAction

/-! After preparation a prefix of any width executes
a simultaneous transition on every tick. Immediately preceding
emissions give its current data. All enabled updates launch the
next commands and the latches hold them until reuse. -/
namespace Rule30.WriteChain.Select.Bank.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Rule30.WriteChain.Bank.Degree (Word)
open Cascade (index settledAt)
attribute [local irreducible] Carrier.ray index

def due (x : Row) (s i : Nat) := settledAt x s i+interval i

def run (x : Row) (s d : Nat) (w : Word) : Nat → Word
  | 0 => w
  | k+1 =>
    let v := run x s d w k
    fun i => v i ^^ effect x s i ((d+k)%4) v

variable {x : Row} {s n t d i : Nat} {w : Word}

theorem past (h : Installed x s) (l : due x s n≤t) (a : i≤n) :
    due x s i≤t := by
  unfold due at *
  have f := enough h (n:=n) (t:=t-interval n) (by omega) a
  have b : interval i≤interval n :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0<2) a)
  omega

theorem storedBefore (h : Installed x s) (l : due x s i≤t) :
    Previous x (index x s i) (interval i) t (stored x s t i) :=
  previous (live h i) l

theorem machine (h : Installed x s) (l : due x s n≤t)
    (p : t%4=d) (a : ∀i,i≤n → stored x s t i=w i) (k : Nat) :
    ∀i,i≤n → stored x s (t+k) i=run x s d w k i := by
  induction k with
  | zero => exact a
  | succ k ih =>
    intro i b
    have g := past h l b
    unfold due at g
    have f := applyAt h (i:=i) (t:=t+k) (d:=(d+k)%4) (w:=run x s d w k)
      (by omega) (by omega) (fun r z => ih r (by omega))
    rw [←Nat.add_assoc,f,ih i b]
    rfl

theorem execute (h : Installed x s) (l : due x s n≤t)
    (p : t%4=d) (a : ∀i,i≤n → stored x s t i=w i) (k : Nat) (b : i≤n) :
    let v := run x s d w k
    let j := index x s i
    Previous x j (interval i) (t+k) (v i) ∧
    Frame x j (interval i) (t+k) (v i) (instruction x s i ((d+k)%4) v) ∧
    stored x s (t+k+1) i=run x s d w (k+1) i := by
  have g : due x s i≤t+k := Nat.le_trans (past h l b) (Nat.le_add_right _ _)
  have y := machine h l p a k
  have c := storedBefore h g
  rw [y i b] at c
  unfold due at g
  dsimp only
  refine ⟨c,frame (live h i) (by change settledAt x s i≤_;omega) (y i b)
    (active h (by omega) (by omega) (fun r u => y r (by omega))),?_⟩
  rw [Nat.add_assoc]
  exact machine h l p a (k+1) i b

end Rule30.WriteChain.Select.Bank.Latch
