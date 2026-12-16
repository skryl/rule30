import Rule30.QuickStopCadencePlane

/-! The even data line at site 84 and the occupancy bit recovered from a later sample at site 30. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Plane

open Triplet (Word Cfg before)

variable {x : Row} {a b c d : Bool} {j : Nat}

theorem data (a b c d : Bool) :
    run (board a b c d) 3 84=a ∧ run (board a b c d) 47 84=c := by
  let z := bits a b c d
  have h : Independent.Entire (seedRow z) z := fun i => east z (i+1) i (by omega)
  have v := (load a b c d).warm
  have q : Triplet.check z=true ∧ Triplet.check (advance z)=true ∧
      Triplet.check (advance (advance z))=true ∧ Triplet.check (advance (advance (advance z)))=true ∧
      raw z 4%2^20=0xa5a8e ∧
      (forward z 3).testBit 83=a ∧ (forward (raw z 4) 3).testBit 83=c := by
    unfold z
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  refine ⟨(h.path v (t:=3) (by decide) 83).trans q.2.2.2.2.2.1,?_⟩
  have e : run (board a b c d) 44=seedRow (raw z 4) := by
    rw [board,show 44=11+(11+(11+11)) by decide,run_add,Triplet.replay q.1,run_add,
      Triplet.replay q.2.1,run_add,Triplet.replay q.2.2.1,Triplet.replay q.2.2.2.1]
    rfl
  have u : Independent.Entire (seedRow (raw z 4)) (raw z 4) :=
    fun i => east _ (i+1) i (by omega)
  rw [show 47=44+3 by decide,run_add,e]
  exact (u.path (Port.init q.2.2.2.2.1) (t:=3) (by decide) 83).trans q.2.2.2.2.2.2

set_option maxRecDepth 5000 in
set_option maxHeartbeats 20000000 in
private theorem mark : ∀ k : Fin (state false).size,∀ i : Fin 16,
    let z := (state false).get k.val+34359738368*i.val
    (forward z 5).testBit 29=decide (sample z=42) ∧
    (forward z 9).testBit 29=decide (sample z=42) := by decide +kernel

theorem marker (r : Loop x b) (p : Bool) : extra (port (cyclicState p b) x)=b := by
  obtain ⟨z,v,l⟩ := Upper.witness x 39
  obtain ⟨k,m⟩ := r.1.2
  change low x%2^35=_ at m
  rw [v.equal (by decide) (by decide)] at m
  have h := mark k ⟨z/34359738368,by omega⟩
  dsimp only at h
  rw [←m,show z%2^35+34359738368*(z/34359738368)=z by omega,←v.read (by decide),r.2] at h
  have go (t : Nat) (g : t≤9) : Upper (run x t) (39-t) (forward z t) := by
    induction t with
    | zero => exact v
    | succ t ih =>
      have y := ih (by omega)
      rw [show 39-t=39-(t+1)+1 by omega] at y
      have w := y.step
      rw [r.1.primed.clock (by omega)] at w
      exact w
  rw [extra,pace r.1.primed,port,←run_add,(transition _ _).2.2.1]
  cases p
  · change (!run x 5 (1+↑(29:Nat)))=b
    rw [go 5 (by decide) 29 (by decide),h.1]
    cases b <;> decide
  change (!run x 9 (1+↑(29:Nat)))=b
  rw [go 9 (by decide) 29 (by decide),h.2]
  cases b <;> decide

end Rule30.Quick.Stop.Free.Port.Cadence.Plane
