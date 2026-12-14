import Rule30.WatchRayGuard

/-!
Three different words with the same two registers and the same side
cell supply all three possible effective symbols after 34 right steps.
-/
namespace Rule30.Watched.Control.Motion.Vault.Ray

inductive Face
  | low | middle | high
  deriving DecidableEq, Repr

def Face.slot : Face → Slot
  | .low => .alternate
  | .middle => .zero
  | .high => .routed

def Face.symbol : Face → Bool × Bool
  | .low => (false,false)
  | .middle => (false,true)
  | .high => (true,true)

def template := Slot.alternate.pattern.bits

set_option maxHeartbeats 10000000
set_option maxRecDepth 6000

private theorem verified (s : Face) :
    let p := s.slot.pattern
    2≤widths p.size p.bits 34 ∧
    (∀ i : Fin 34, readout p.bits i.val=readout template i.val) ∧
    readout p.bits 34=s.symbol := by
  cases s <;> decide +kernel

theorem face {s : Face} {x : Nat} (h : s.slot.pattern.has x) :
    (∀ i<34,readout x i=readout template i) ∧ readout x 34=s.symbol := by
  obtain ⟨w,a,b⟩ := verified s
  have e := history (Match.same h) w
  exact ⟨fun i hi => (e i (by omega)).trans (a ⟨i,hi⟩),(e _ (by decide)).trans b⟩

end Rule30.Watched.Control.Motion.Vault.Ray
