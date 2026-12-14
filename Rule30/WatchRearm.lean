import Rule30.WatchPulse

/-!
Reinitialize the low register from arbitrary right words, while
allowing all higher data and all pending commands to persist.
-/
namespace Rule30.Watched.Control.Store.Replay

def rinse : List Nat := [2385,3,3]

def fresh (w : Nat) := out [3,3] (act 2385 (w <<< 1))

def base : Nat := 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa

def warm : Nat := feed (plan [3,3]) base

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem seed (w : Nat) : Match (act 2385 (w <<< 1)) base 530 := by
  have z : ∀ i : Fin 530, base.testBit i.val=decide (i.val%2=1) := by decide +kernel
  intro i hi
  exact (alternating (tick false (w <<< 1)) 265 i hi).trans (z ⟨i,hi⟩).symm

private theorem rearm_core (cs : List Nat) (w : Nat) :
    Held (fresh w) true ∧
    Gap (input (rinse++cs) w) 2394 (input cs (fresh w)) ∧
    Match (fresh w <<< 1) warm 522 ∧
    fresh w <<< 1=feed (plan rinse) (w <<< 1) := by
  obtain ⟨h,k,m,a⟩ := Replay.restore (n:=522) (q:=true) [3,3] cs
    (by decide) (seed w) (by decide +kernel) (by decide +kernel)
  refine ⟨h,?_,m,?_⟩
  · exact (jump (2385::3::3::cs) (w <<< 1) (by simp [Nat.testBit_shiftLeft])).trans k
  rw [rinse,sequence]
  exact a

theorem armed (w : Nat) : Held (fresh w) true := (rearm_core [] w).1

theorem synced (w : Nat) : Match (fresh w <<< 1) warm 522 := (rearm_core [] w).2.2.1

theorem rearm (cs : List Nat) (w : Nat) :
    Gap (input (rinse++cs) w) 2394 (input cs (fresh w)) := (rearm_core cs w).2.1

theorem fresh_trace (w : Nat) : fresh w <<< 1=feed (plan rinse) (w <<< 1) :=
  (rearm_core [] w).2.2.2

theorem rinse_length : (plan rinse).length=2394 := by rw [rinse,cost];rfl

end Rule30.Watched.Control.Store.Replay
