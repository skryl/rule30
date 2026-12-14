import Rule30.PulseRoute
import Rule30.PulseFlipT
import Rule30.PulseFlipF
import Rule30.PulseDriftT
import Rule30.PulseDriftF

/-!
A fixed incoming instruction exchanges the two signal positions.
The 1170-tick interval includes a common boundary trace for both
input values.
-/
namespace Rule30.Rotor.Front.Pulse
open Ruler flipTCheck flipFCheck driftTCheck driftFCheck
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 6000

variable {y : Row} {a k w : Nat}

private def projection (i : Nat) := (0x5931280a2820594a31302c4710310a064a2820594a300a2c10594a2c28102831472010310a064a282010594a0a2c10 >>> (8*i)) &&& 255

private theorem narrow (h : Mark wide a w k y) : Mark middle a w k y := by
  have cover : ∀ i : Fin wide.count,
      projection i<middle.count ∧ wide.word i &&& mask middle.width=middle.word (projection i) := by
    decide +kernel
  obtain ⟨i,p,f⟩ := h.2
  obtain ⟨j,e⟩ := cover ⟨i,p⟩
  refine ⟨h.1,_,j,fun t ht => ?_⟩
  rw [← e,Nat.testBit_and,show mask middle.width=Rule30.Plan.Packed.ones _ by rfl,
      Rule30.Plan.Packed.ones_bit,decide_eq_true ht,Bool.and_true,
      f _ (Nat.lt_of_lt_of_le ht (by decide))]

private theorem bridge (u : SharedAs flipTWord y 0 390)
    (v : Shared (frame y 390) 0 780) : SharedAs flipTWord y 0 1170 := by
  have same : samePins (evolve flipTWord 390) approachWord 1302 780=true := by decide +kernel
  intro i hi t ht
  by_cases early : i<390
  · exact u i early t ht
  have z := v (i-390) (by omega) t ht
  rw [← add,show 390+(i-390)=i by omega,Nat.zero_add] at z
  rw [z,Nat.zero_add]
  have d := samePins.read same (i-390) (by omega) t ht
  rw [← evolve_add,show 390+(i-390)=i by omega] at d
  exact d.symm

theorem flipTEnd (h : Mark entry 0 flipTWord 2817 y) :
    Mark entry 972 approachWord 2331 (frame y 1170) ∧ SharedAs flipTWord y 0 1170 := by
  obtain ⟨a,u⟩ := h.cross flipT (ref:=flipTWord) (q:=0) (i:=78) (by decide +kernel) (by decide)
  have b : Mark throughT 0 driftTWord 2339 (frame y 390) := a.change (by decide +kernel)
  obtain ⟨c,v⟩ := b.travel driftT (q:=0) (i:=37) (by decide +kernel) (by decide)
  have d : Mark middle 486 coastWord 2152 _ := (narrow c).change (by decide +kernel)
  obtain ⟨e,s⟩ := coast486 d
  rw [← add,← add] at e
  exact ⟨e,bridge u (v.combine s)⟩

theorem flipFEnd (h : Mark entry 0 flipFWord 2836 y) :
    Mark entry 991 approachWord 2331 (frame y 1170) ∧ SharedAs flipTWord y 0 1170 := by
  obtain ⟨a,u⟩ := h.cross flipF (ref:=flipTWord) (q:=0) (i:=78) (by decide +kernel) (by decide)
  have b : Mark throughF 0 driftFWord 2348 (frame y 390) := a.change (by decide +kernel)
  obtain ⟨c,v⟩ := b.travel driftF (q:=0) (i:=16) (by decide +kernel) (by decide)
  have d : Mark middle 505 coastWord 2152 _ := c.change (by decide +kernel)
  obtain ⟨e,s⟩ := coast505 d
  rw [← add,← add] at e
  exact ⟨e,bridge u (v.combine s)⟩

end Rule30.Rotor.Front.Pulse
