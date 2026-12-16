import Rule30.CouplerDriveResult
import Rule30.CouplerCompactWitness

/-! A nonempty family of prefixes through graph level 188 on the
period-22 chart. The rightmost bit is still free at each tick. -/
namespace Rule30.Coupler.Wicket.Cell.Drive.Graph

set_option maxRecDepth 4096
set_option maxHeartbeats 420000
set_option Elab.async false

def frame (t : Nat) := Compact.read 0 Compact.two ((t+11)%22)

theorem transition (t : Nat) (i : Int) (b : i<198) :
    step (frame t) i=frame (t+1) i := by
  have e := Compact.turn (Compact.fromChart (Compact.witness 0)) (t+11) i (by omega)
  rw [show t+11+1=t+1+11 by omega] at e
  exact e

theorem observed (t : Nat) : frame t 9=east t ∧ frame t 10=signal 0x297054 t := by
  have f : ∀j : Fin 22,frame j.val 9=east j.val ∧ frame j.val 10=signal 0x297054 j.val :=
    by decide +kernel
  have z := f ⟨t%22,by omega⟩
  dsimp only [frame,east,signal] at z ⊢
  rw [Nat.mod_add_mod,Nat.mod_mod] at z
  exact z

theorem chart : Open (clock (repeats 0x297054)) 188 := by
  refine ⟨fun t => (⟨t%22,by omega⟩ : Fin 22),fun t i => frame t (10+↑i),?_⟩
  intro t
  refine ⟨⟨(observed t).2,by dsimp;omega⟩,?_⟩
  intro i l
  dsimp only
  rw [←transition t _ (by omega),step]
  cases i with
  | zero =>
    change localRule (frame t 9) _ _=localRule (east (t%22)) _ _
    rw [(observed t).1,east,east,Nat.mod_mod]
    rfl
  | succ i =>
    rw [stepAt]
    congr 2 <;> omega

theorem reachable (n : Nat) (b : n≤188) :
    Walk (layer (clock (repeats 0x297054)) n) :=
  (projection _ _).mp (narrow chart b)

theorem general (n : Nat) (b : n≤188) : Walk (layer (clock low) n) := by
  apply (projection _ _).mp
  obtain ⟨s,y,w⟩ := narrow chart b
  refine ⟨s,y,?_⟩
  intro t
  refine ⟨⟨?_,(w t).1.2⟩,(w t).2⟩
  intro e
  have z := (w t).1.1
  rw [repeats,e] at z
  exact z.trans (by decide)

end Rule30.Coupler.Wicket.Cell.Drive.Graph
