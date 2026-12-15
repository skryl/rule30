import Rule30.CompassQueueFlareGrowthMixed

/-! Exact language of the growing four-phase program on arbitrary
initial tapes. D is an immediate mark in the first generation.
A and B select the two sorts of nonempty descendants. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Classify
open Pulse (Word)
open CTS (next)

def test (w : Word) : Prop :=
  let A := Seen 0 0 w
  let B := Seen 1 0 w
  Seen 3 0 w ∨
    if w.length%4=0 then A ∧ B
    else if w.length%4=1 then A
    else if w.length%4=2 then B
    else A ∨ B

theorem silence (w : Word) : Quiet (begin w) ↔ ¬test w := by
  change Quiet (row 0 w) ↔ _
  rw [generation,Nat.zero_add]
  have A : true∈packets 0 w ↔ Seen 0 0 w := named ..
  have B : false∈packets 0 w ↔ Seen 1 0 w := named ..
  rcases show w.length%4=0 ∨ w.length%4=1 ∨ w.length%4=2 ∨ w.length%4=3 by omega with e|e|e|e
  · rw [modRow (i:=w.length) (j:=even false) _ e]
    change _ ∧ Even false _ ↔ _
    rw [evenTest]
    by_cases a : Seen 0 0 w <;> simp [test,e,A,B,a]
  · rw [modRow (i:=w.length) (j:=odd false) _ e]
    change _ ∧ Odd false _ ↔ _
    rw [oddTest]
    simp [test,e,A,B]
  · rw [modRow (i:=w.length) (j:=even true) _ e]
    change _ ∧ Even true _ ↔ _
    rw [evenTest]
    simp [test,e,A,B]
  rw [modRow (i:=w.length) (j:=odd true) _ e]
  change _ ∧ Odd true _ ↔ _
  rw [oddTest]
  simp [test,e,A,B]

theorem language (w : Word) : Halts next target.marked (begin w) ↔ test w := by
  have h := silence w
  unfold Quiet at h
  exact ⟨fun a => Classical.byContradiction (fun b => h.mpr b a),
    fun a => Classical.byContradiction (fun b => h.mp b a)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Classify
