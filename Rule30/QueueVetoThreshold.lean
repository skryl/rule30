import Rule30.QueueVetoSharp

/-!
The counterexample to a 114-cell preparation changes the actual
first report at the original station. It also obstructs a guarantee
which asks only for the pair 01 and ignores the packet contents.
-/
namespace Rule30.QueueVeto.Relay
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed
open MovingLink MovingLink.Relay

variable {x : Row} {b : Int} {w n t : Nat}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem delay : inspect (fun _ _ => true) 295 3 alternate=true := by
  decide +kernel

theorem absent (b : Int) :
    ∀ i≤294, ¬hit (run (lay b 3 alternate) i) b := by
  intro i l
  exact ((inspected delay b).1.1 i (by omega)).2

def Reports (n : Nat) := ∀ y d a r, Loaded y d n (word a r) →
  if a || r then First y d (if a then 112 else 294) else ∀ i, ¬hit (run y i) d

theorem threshold (n : Nat) : Reports n ↔ 115≤n := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro s
    have z : First (lay 0 3 alternate) 0 294 := h _ _ false true
      ((shorter 0).1.take (by omega) (by simp [agree]))
    exact absent 0 294 (by decide) z.1
  intro k y d a r h
  have u := controls (a:=a) (r:=r) (h.take k (by simp [agree])) 0
  split
  · rename_i g
    rw [if_pos g] at u
    simpa using u.1
  rename_i g
  rw [if_neg g] at u
  simpa using u 0

end Rule30.QueueVeto.Relay
