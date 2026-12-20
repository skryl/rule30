import Rule30.BobbinLogicReturnWingsSelect

/-! On either selected address, both unbounded populations and all
four controller words disappear. Blocks of five counter units have
no net phase shift and vanish in at most two sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Choice
open Drift (Sends)
open Action (act below)
open Tap (fields)
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

def x (b : Bool) := if b then 1 else 3
def y (b : Bool) := if b then 3 else 0
def flow (b : Bool) := 3 :: (signal b ++ clear b)
def Address (m n : Nat) (b : Bool) := m%5=x b ∧ n%5=y b

theorem base (b : Bool) :
    Sends (flow b) (fields (x b) (y b)) (signal b ++ rest b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem insert {s u v w t z : Tape} (h : Sends (act u s) v (act u s) [])
    (e : Sends s (u ++ w) t z) : Sends s (u ++ v ++ w) t z := by
  unfold Sends at e ⊢
  simp only [Action.append,below.product,h.1,h.2,List.append_nil] at e ⊢
  exact e

theorem gone3 (l : Tape) (h : l ≠ []) : Sends l (Reel.ticks 3 5) l [] := by
  cases l with
  | nil => exact False.elim (h rfl)
  | cons a l =>
    have g : send a (Reel.ticks 3 5)=⟨a,[]⟩ := (show ∀a,send a (Reel.ticks 3 5)=⟨a,[]⟩ by decide +kernel) a
    exact (Sends.row g).thenRun (Sends.empty l)

theorem gone2 (l : Tape) (h : l ≠ []) : Sends (2::l) (Reel.ticks 2 5) (2::l) [] :=
  (Sends.row (show send 2 (Reel.ticks 2 5)=⟨2,Reel.ticks 3 5⟩ by decide +kernel)).thenRun
    (gone3 l h)

theorem left {b : Bool} {m n : Nat} {t z : Tape} (e : Sends (flow b) (fields m n) t z) :
    Sends (flow b) (fields (m+5) n) t z := by
  have h : Sends (act Tap.p (flow b)) (Reel.ticks 2 5) (act Tap.p (flow b)) [] := by
    rw [flow,act,show (send 3 Tap.p).write=2 by decide +kernel]
    apply gone2
    intro f
    have g := congrArg List.length f
    rw [Action.length] at g
    cases b <;> contradiction
  simp only [fields,List.append_assoc] at e
  rw [fields,Nat.add_comm m 5,Reel.ticks_add]
  simpa only [List.append_assoc] using insert h e

theorem right {b : Bool} {m n : Nat} {t z : Tape} (e : Sends (flow b) (fields m n) t z) :
    Sends (flow b) (fields m (n+5)) t z := by
  have h := gone3 (act (Tap.p ++ Reel.ticks 2 m ++ Tap.s ++ Reel.ticks 3 n) (flow b))
    (by intro f;have g := congrArg List.length f;rw [Action.length] at g;contradiction)
  rw [fields,Reel.ticks_add,←List.append_assoc _ (Reel.ticks 3 n)]
  exact insert h e

theorem drain {b : Bool} {m n : Nat} (e : Address m n b) :
    Sends (flow b) (fields m n) (signal b ++ rest b) [] := by
  have h (u v : Nat) : Sends (flow b) (fields (x b+5*u) (y b+5*v)) (signal b ++ rest b) [] := by
    induction u with
    | zero =>
      induction v with
      | zero => exact base b
      | succ v ih => rw [Nat.mul_succ,←Nat.add_assoc];exact right ih
    | succ u ih => rw [Nat.mul_succ,←Nat.add_assoc];exact left ih
  have g := h (m/5) (n/5)
  rw [←e.1,←e.2,Nat.mod_add_div,Nat.mod_add_div] at g
  exact g

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Choice
