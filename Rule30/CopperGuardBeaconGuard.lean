import Rule30.CopperGuardBeaconVisit

/-!
The single phase 6 mod 24 is safe from the very beginning.
The literal loading records and the resulting first generation
have a zero at all of those phases, independently of the data.
-/
namespace Rule30.Copper.GuardBeacon
open Rotor.Front.Pair.Compass
open CTS (Program)
open Pulse (Word)
open GuardFork (span blocks zeros mark)
open GuardSentinel (program)

def Safe (k : Nat) (w : Word) := ∀ i, (k+i)%24=6 → w[i]?≠some true

theorem nil (k : Nat) : Safe k [] := by simp [Safe]

theorem extend {k : Nat} {w : Word} (h : k%24≠6) (a : Safe (k+1) w) :
    Safe k (true::w) := by
  intro i f
  cases i with
  | zero => omega
  | succ i => exact a i (by omega)

theorem blank (k m : Nat) : Safe k (zeros m) := by
  intro i _ e
  have g := List.mem_of_getElem? e
  simp [zeros] at g

theorem chain {k : Nat} {v w : Word} (a : Safe k v) (b : Safe (k+v.length) w) :
    Safe k (v++w) := by
  intro i e
  by_cases f : i<v.length
  · rw [List.getElem?_append_left f]
    exact a i e
  rw [List.getElem?_append_right (by omega)]
  exact b _ (by omega)

theorem safeMark (k n j : Nat) (e : (k+j)%24≠6) : Safe k (mark n j) := by
  apply chain (blank _ _)
  rw [zeros,List.length_replicate]
  exact extend e (blank _ _)

theorem span24 (p : Program) : span (program p)=24*p.size := by
  change 12*(2*p.size)=24*p.size
  omega

theorem cost24 (p : Program) (w : Word) :
    GuardFork.cost (program p) w=24*(w.length*p.size) := by
  rw [GuardFork.cost,span24,Nat.mul_left_comm]

theorem series (p : Program) (w : Word) (k a r : Nat) (h : k%24=r) (e : r+a=7 ∨ r+a=9) :
    Safe k (blocks (fun b => mark (span (program p)) (a+b.toNat)) w) := by
  induction w generalizing k with
  | nil => exact nil _
  | cons b w ih =>
    rw [blocks]
    apply chain
    · exact safeMark _ _ _ (by cases b <;> simp [Bool.toNat] <;> omega)
    apply ih
    rw [GuardFork.markSize _ _ (by have := GuardFork.large (program p);cases b <;> simp [Bool.toNat] <;> omega),span24]
    omega

theorem firstBatch (p : Program) (w : Word) : Safe 0 (GuardFork.input (program p) w true) := by
  apply extend (by decide)
  apply chain
  · exact series p w 1 6 1 rfl (Or.inl rfl)
  rw [GuardFork.literalSize,cost24,GuardFork.extra,if_pos rfl]
  exact extend (by omega) (blank _ _)

theorem secondBatch (p : Program) (w : Word) :
    Safe (GuardFork.index (program p) w) (GuardFork.output (program p) w true) := by
  have h : GuardFork.index (program p) w%24=3 := by
    rw [GuardFork.index,GuardFork.early,GuardFork.cycle,cost24]
    omega
  apply extend (by omega)
  apply extend (by omega)
  exact series p w _ 4 5 (by omega) (Or.inr rfl)

end Rule30.Copper.GuardBeacon
