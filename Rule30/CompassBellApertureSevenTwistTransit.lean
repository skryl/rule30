import Rule30.CompassBellApertureSevenTwistTable

namespace Rule30.Watched.Control.Seven.Edge.Twist

def window (g : Command) (b : Bool) (x : Nat) :=
  Motion.prepend 30 (glyph g) (half b x)

theorem writeResult (g : Command) (b : Bool) (x : Nat) :
    Motion.result (write g b) (half b x)=train (settled g b-2) (window g b x) := by
  rcases g with ⟨p,q⟩
  cases p <;> cases q <;> cases b <;> rfl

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

set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

theorem stateChecked (b : Bool) :
    Motion.check 1 3 (fun x => x.testBit 2 == b) (prepare b) ⟨38,fleet⟩=true := by
  cases b <;> decide +kernel

variable {x : Nat}

theorem phaseGap (b : Bool) (h : Onward x) :
    Gap (row (extend x)) (7*beginPhase b) (row (half b x)) ∧
    (half b x).testBit 2=b := by
  obtain ⟨a,v⟩ := Motion.sound (x:=x) (p:=⟨38,fleet⟩) h (stateChecked b)
  rw [prepare,Motion.legal,Motion.Op.ok,Bool.true_and] at a
  refine ⟨recorded _ _ a,?_⟩
  rw [initial (half b x) 3 2 (by decide)]
  exact beq_iff_eq.mp v

theorem crossing (g : Command) (b : Bool) (h : Onward x) :
    ∃ y,Onward y ∧
      Gap (row (train (settled g b-2) (window g b x))) (7*wait g b) (row y) := by
  obtain ⟨a,v⟩ := Motion.sound (x:=x) (p:=⟨38,fleet⟩) h (checked g b)
  let p := prepare b
  let w := write g b
  let t := tour (wait g b)
  obtain ⟨_,_,_,e,f⟩ := Motion.join p (w++t) alternating x
  obtain ⟨_,_,_,r,u⟩ := Motion.join w t alternating (half b x)
  have k : Motion.result p x=half b x := rfl
  change Motion.legal (p++(w++t)) x=true at a
  change fleet.contains (Motion.result (p++(w++t)) x%2^38)=true at v
  rw [f,k,u,Bool.and_eq_true,Bool.and_eq_true] at a
  rw [e,k,r] at v
  rw [←writeResult]
  exact ⟨_,List.contains_iff_mem.mp v,recorded _ _ a.2.2⟩

theorem measured (g : Command) (b : Bool) :
    2≤settled g b ∧ settled g b≤4 ∧
    7*wait g b+70*(4-settled g b)+7*beginPhase (next g b)=280 := by
  rcases g with ⟨p,q⟩
  cases p <;> cases q <;> cases b <;> decide

theorem advance (g : Command) (b : Bool) (h : Onward x) :
    ∃ y,Onward y ∧ Gap (row (train 3 (window g b x))) 280 (row (half (next g b) y)) := by
  obtain ⟨z,k,v⟩ := crossing g b h
  obtain ⟨y,m,q⟩ := k.carry (4-settled g b)
  obtain ⟨l,u,t⟩ := measured g b
  let n := 1+(4-settled g b)
  have p := transport n v
  rw [Rotor.trainAdd,show n+(settled g b-2)=3 by unfold n;omega] at p
  have d := transport 1 q
  rw [Rotor.trainAdd] at d
  have e := (p.trans d).trans (phaseGap (next g b) m).1
  rw [t] at e
  exact ⟨y,m,e⟩

end Rule30.Watched.Control.Seven.Edge.Twist
