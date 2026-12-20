import Rule30.LampStopBorrowDrumBlock
import Rule30.LampStopBorrowTripleExit

/-!
Exact input digit stream seen eight parallel lines beyond the first
triple subtractor. Each ten-tick packet satisfies the same exclusion
certificate for both operands and each of the six reachable keys.
-/
namespace Rule30.LampStop.Borrow.Drum
open Diagonal (Digit)
open Diagonal.Packets (readAt)
open Triple (push advance trim key line Mode packet stop)

def emitted : List Digit → List Digit → List Digit
  | _,[] => []
  | s,d::w => push d s :: emitted (advance d s) w

theorem emit_trim (s w : List Digit) : emitted (trim s) w=emitted s w := by
  cases w with
  | nil => rfl
  | cons d w => rw [emitted,emitted,Triple.push_trim,Triple.reduced]

theorem passed {x : Row} {j : Int} {t n : Nat} {u : List Digit}
    (a : Reads x (j-1) t u) :
    Reads x (j+2*↑n-1) (t+n) (emitted (line x j t n) u) := by
  induction u generalizing t with
  | nil => intro i l;simp [emitted] at l
  | cons d u ih =>
    have r : readAt x (j-1) t=d := a 0 (by simp)
    have e : Reads x (j-1) (t+1) u := by
      intro i l
      rw [show t+1+i=t+(i+1) by omega,a _ (by simp [l])]
      rfl
    have f := ih e
    rw [Triple.step,r] at f
    intro i l
    cases i with
    | zero => rw [Nat.add_zero,Triple.passing,r];rfl
    | succ i =>
      rw [show t+n+(i+1)=t+1+n+i by omega]
      exact f i (by simpa [emitted] using l)

theorem passed_key {x : Row} {j : Int} {t : Nat} {u : List Digit} {g h r : Bool}
    (a : Reads x (j-1) t u) (e : trim (line x j t 9)=key g h r) :
    Reads x (j+16-1) (t+8) (emitted ((key g h r).take 8) u) := by
  rw [←e,Triple.take_line _ _ _ _ _ (by decide),emit_trim]
  exact passed (n:=8) a

private def mismatch (u : List Digit) (d : Fin 8) : Fin 6 :=
  if u[0]? ≠ some (target (8-d.val)) then 0 else
  if u[1]? ≠ some (target (8-d.val+1)) then 1 else
  if u[2]? ≠ some (target (8-d.val+2)) then 2 else
  if u[3]? ≠ some (target (8-d.val+3)) then 3 else
  if u[4]? ≠ some (target (8-d.val+4)) then 4 else 5

private def check (u : List Digit) :=
  u.length=10 ∧ (∀p : Fin 3,score cap p u≤cap p) ∧
  (∀i : Fin 10,score cap 0 (u.drop i.val)≤13) ∧
  (∀d : Fin 8, u[(mismatch u d).val]? ≠ some (target (8-d.val+(mismatch u d).val)))

private theorem of_check {u : List Digit} (c : check u) : Block u :=
  ⟨c.1,c.2.1,c.2.2.1,fun d => ⟨mismatch u d,c.2.2.2 d⟩⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem packet_checked (g h r q : Bool) : Block (emitted ((key g h r).take 8) (packet q)) := by
  apply of_check
  unfold check
  cases g <;> cases h <;> cases r <;> cases q <;> decide +kernel

theorem end_checked (g h r : Bool) :
    Block (emitted ((key g h r).take 8) (stop++Mode.third.suffix)) := by
  apply of_check
  unfold check
  cases g <;> cases h <;> cases r <;> decide +kernel

end Rule30.LampStop.Borrow.Drum
