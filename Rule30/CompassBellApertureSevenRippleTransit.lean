import Rule30.CompassBellApertureSevenRippleCheck

namespace Rule30.Watched.Control.Seven.Edge.Ripple

theorem tracks {p : Cases} {x : Nat} (h : p.has x) (c : Nat) (ops : Motion.Program) :
    (walk c p ops).has (Motion.result ops x) := by
  induction ops generalizing p x with
  | nil => exact h
  | cons op ops ih => exact ih (Motion.grow_ok h c op)

theorem reversed {b : Bool} {x : Nat} (h : (before b).has x) :
    x.testBit index=b ∧ (after b).has (invert x) := by
  obtain ⟨l,w,_⟩ := checked b
  have f : index<(before b).width := by unfold index;omega
  have v := List.all_eq_true.mp w _ h
  refine ⟨(initial x _ _ f).trans (beq_iff_eq.mp v),?_⟩
  apply List.mem_map.mpr
  refine ⟨_,h,?_⟩
  rw [invert,invert,Nat.xor_mod_two_pow,show (after b).width=(before b).width by rfl,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_of_lt (by decide : 1<2) f)]

private theorem recorded (k x : Nat) (l : Motion.legal (tour k) x=true) :
    Gap (row x) (7*k) (row (Motion.result (tour k) x)) := by
  induction k generalizing x with
  | zero => exact Gap.refl _
  | succ k ih =>
    change ((!x.testBit 0) && Motion.legal (tour k) (update x))=true at l
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp l
    rw [Nat.mul_succ,Nat.add_comm]
    have h : x.testBit 0=false := by simpa using u
    exact (pulse h).trans (ih _ v)

theorem lead (b : Bool) :
    Motion.check 1 1 (fun _ => true) (leading b) ⟨38,fleet⟩=true := by cases b <;> decide +kernel

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

theorem contact {x : Nat} (u : Onward x) (b : Bool) :
    ∃ z,z.testBit index=b ∧
      Gap (row (train 2 (Twist.window keep b x))) 28 (row z) ∧
      ∃ y,Onward y ∧ Gap (row (extend (invert z))) 252 (row (Twist.half (!b) y)) := by
  let z := Motion.result (leading b) x
  have a : (before b).has z := tracks (p:=⟨38,fleet⟩) (x:=x) u _ _
  obtain ⟨q,v⟩ := reversed a
  refine ⟨z,q,?_,?_⟩
  · have l := (Motion.sound (p:=⟨38,fleet⟩) (x:=x) u (lead b)).1
    obtain ⟨_,_,_,e,f⟩ := Motion.join (Twist.prepare b) (reload++tour 4) alternating x
    obtain ⟨_,_,_,r,s⟩ := Motion.join reload (tour 4) alternating (Twist.half b x)
    have k : Motion.result (Twist.prepare b) x=Twist.half b x := rfl
    rw [leading,f,k,s,Bool.and_eq_true,Bool.and_eq_true] at l
    unfold z
    rw [leading,e,k,r]
    exact recorded _ _ l.2.2
  obtain ⟨l,w⟩ := (checked b).2.2 v
  have p : Onward (Motion.result (trailing b) (invert z)) := w
  have f := (wallStep (recorded _ _ l)).trans (Twist.phaseGap (!b) p).1
  rw [show 7*(if b then 28 else 32)+7*Twist.beginPhase (!b)=252 by cases b <;> rfl] at f
  exact ⟨_,p,f⟩

end Rule30.Watched.Control.Seven.Edge.Ripple
