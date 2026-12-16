import Rule30.MovingLinkDeep
import Rule30.MovingLinkRest
import Rule30.MovingLinkRhythm

/-! The angular discrepancy test and its consequences, with all
533 boundary phases covered by kernel-checked proofs. -/
namespace Rule30.MovingLink.Angle

theorem profile (p : Fin 533) : Rated p.val := by
  by_cases e : p.val=376
  · rw [e]
    exact Phase376.ruled
  exact remainder p e

theorem drop : Drop := tested fun p => (profile p).excludes p.isLt

variable {x : Row} {d : Int} {r : Nat} {s : Nat → Nat}

theorem bound (h : Course.Steps x d r) : r≤31376 := fixed drop h

theorem drift (h : March x d s) (C : Nat)
    (l : ∀ j, s j≤53*j+C) (u : ∀ j, 53*j≤s j+C) : False :=
  variableDelay drop h C l u

/-- A later indexed station (k+1) is used here because s(k+1)
bounds the end of the quiet interval at k. -/
theorem fluctuation (h : March x d s) (j n : Nat) (l : 263*n≤s j) :
    ∃ k, s k≤s j+128*n ∧
      41*s j+2173*(k+1)+n≤41*s (k+1)+2173*j+4252 := by
  obtain ⟨i,b,e⟩ := upperWitness (h.phase j) (h.damaged j)
  obtain ⟨u,v,_,g,w,q⟩ := descend drop e l
  obtain ⟨k,a,f⟩ := h.cover u
  have m := ((h.clean k).1 (u-s k) (by omega)).1
  rw [←run_add] at m
  have y := lowerBound (h.phase k) m (by rwa [Nat.add_sub_of_le a])
  unfold rank at q
  exact ⟨k,by omega,by omega⟩

/-- Even a linear timing allowance of one tick per 600 repairs,
plus any fixed slack, cannot sustain an infinite march. -/
theorem corridor (h : March x d s) (C : Nat)
    (l : ∀ j, 600*s j≤31801*j+C) (u : ∀ j, 31799*j≤600*s j+C) : False := by
  let n := 100000+2*C
  have a := u (5*n)
  have b := l (5*n)
  obtain ⟨k,r,q⟩ := fluctuation h (5*n) n (by unfold n at *;omega)
  have f := u k
  have g := l (k+1)
  unfold n at *
  omega

end Rule30.MovingLink.Angle
