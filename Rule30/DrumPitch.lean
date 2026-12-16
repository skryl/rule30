import Rule30.DrumPitchTag

/-! A real feedback path for any low-register Pitch lamp in one slot.
Multiple samples of one bit here remain copies of that bit. -/
namespace Rule30.DrumPitch
open Penta
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem feedback (n : Nat) (v b : Bool) (tail : Row) (r k : Nat) (l : k<n) :
    let x := row n v b tail
    Tern.pin x (due n (r+1))=xor (Tern.lamp x (issue n r k)) v := by
  have a : Tern.lamp (row n v b tail) (issue n r k)=state v b r := emits n v b tail r k l
  change Tern.pin (row n v b tail) _=_
  rw [a]
  exact delivery n v b tail (r+1)

theorem persistent (n : Nat) (v b : Bool) (tail : Row) (r k d : Nat) (l : k<n) :
    let x := row n v b tail
    run (Tern.invert x (issue n r k)) (39*due n (r+1+d)-(39*issue n r k+8))
      (site (due n (r+1+d)))=(!Tern.pin x (due n (r+1+d))) := by
  have u : Tern.pin (row n v b tail) (due n (r+1+d))=state v b (r+1+d) := delivery n v b tail _
  exact (changed_delivery n v b tail r k d l).trans (congrArg Bool.not u.symm)

theorem pitchPath (R : Nat) (h : 2≤R) (v b : Bool) (tail : Row) (r i : Nat)
    (l : i<15*R) (e : i%5=4) :
    let x := row (depth R) v b tail
    let j := Pitch.width R*r+i
    let m := Pitch.width R*(r+1)
    Tern.holds x m 0 ∧
    Tern.pin x m=xor (Tern.lamp x j) v ∧
    ∀ d, let u := Pitch.width R*(r+1+d)
         run (Tern.invert x j) (39*u-(39*j+8)) (site u)=(!Tern.pin x u) := by
  have z : i/5<depth R := by unfold depth;omega
  have a : Pitch.width R*r+i=issue (depth R) r (i/5) := by
    rw [issue,pitchWidth R (by omega),issueAt]
    congr 1
    omega
  rw [a,← pitchWidth R (by omega)]
  refine ⟨(display ..).mpr (restored _ _ _ _ _),feedback _ _ _ _ _ _ z,?_⟩
  intro d
  exact persistent _ _ _ _ _ _ d z

theorem child {Q : Type} {p : Counter.Program Q} (c : Pitch.Code Q)
    (b : Bool) (tail : Row) (r : Nat) (t : Triad.Token Q) (i : Nat)
    (d : Pitch.scheduled p c t false i) :
    let x := row (depth c.size) false b tail
    let j := Pitch.width c.size*r+i
    let m := Pitch.width c.size*(r+1)
    Tern.pin x m=Tern.lamp x j ∧
    run (Tern.invert x j) (39*m-(39*j+8)) (site m)=(!Tern.pin x m) := by
  obtain ⟨k,a,l,rfl⟩ := d
  have e : k<(Triad.emit p false t).length := by
    apply Nat.lt_of_not_ge
    intro g
    rw [List.getElem?_eq_none g] at l
    contradiction
  have := Triad.limit p false t
  have u := pitchPath c.size c.large false b tail r _
    (Pitch.bounded c false (show k<3 by omega) a) (Pitch.aligned c false k a)
  exact ⟨by simpa using u.2.1,u.2.2 0⟩

end Rule30.DrumPitch
