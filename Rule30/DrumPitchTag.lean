import Rule30.DrumPitchRun
import Rule30.PentaPitchEmit

/-! Exactly the low-register, no-toggle Pitch interface, using ordinary
Rule 30 through the end of every slot. No external pin writes are made.
The delay reaches the very next slot, not Pitch's full affine address. -/
namespace Rule30.DrumPitch
open Penta Two.Feedback
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def depth (R : Nat) := 4*R-1

theorem pitchWidth (R : Nat) (h : 1≤R) : period (depth R)=Pitch.width R := by
  unfold period depth Pitch.width
  omega

theorem display (x : Row) (k : Nat) (s : Digit) :
    Tern.holds x k s ↔ packet (stage x k) s := by
  have e (j : Nat) : Tern.frame x k (0+j)=stage x k (4+j) := by
    rw [Tern.frame,stage]
    congr 1
    omega
  unfold Tern.holds packet Packet.Has
  simp only [e]

theorem observe (n : Nat) (v b : Bool) (tail : Row) (r i : Nat) (h : i<5*n+4) :
    let x := row n v b tail
    let k := due n r+i
    Tern.pin x k=(if i=0 then state v b r else false) ∧
      ∀ s, Tern.holds x k s →
        Tern.lamp x k=Cord.beam (Tern.pin x k) s ∧
        Tern.holds x (k+1) (Five.act (Tern.pin x k) s) := by
  have u := block n v b tail r i h
  have a := u.1
  rw [tapAt] at a
  refine ⟨a,?_⟩
  intro s z
  have q := u.2 s ((display ..).mp z)
  rw [lightAt,← rowStep,← display] at q
  change Tern.pin (row n v b tail) (due n r+i)=_ at a
  rw [a]
  exact q

theorem afterInput (n : Nat) (v b : Bool) (tail : Row) (r i : Nat) (l : i<5*n+4) :
    Tern.holds (row n v b tail) (due n r+(i+1))
      (Five.eval (state v b r::Pitch.zeros i) (Tern.phase false)) := by
  induction i with
  | zero =>
    have a := observe n v b tail r 0 (by omega)
    have w := a.2 0 ((display ..).mpr (restored n v b tail r))
    rw [a.1] at w
    exact w.2
  | succ i ih =>
    have a := observe n v b tail r (i+1) l
    have w := (a.2 _ (ih (by omega))).2
    rw [a.1,if_neg (by omega)] at w
    rw [Pitch.addZeros,show state v b r::(Pitch.zeros i++Pitch.zeros 1)=
      (state v b r::Pitch.zeros i)++[false] by rfl,Five.compose]
    exact w

theorem storeAt (R : Nat) (h : 2≤R) (v b : Bool) (tail : Row) (r : Nat) :
    Tern.holds (row (depth R) v b tail) (due (depth R) r+15*R)
      (Pitch.saved false (state v b r)) := by
  have u := afterInput (depth R) v b tail r (15*R-1) (by unfold depth;omega)
  rw [show 15*R-1+1=15*R by omega,← Pitch.front,Pitch.store h] at u
  exact u

theorem tag (R : Nat) (h : 2≤R) (v b : Bool) (tail : Row) (r i : Nat) (q : Bool)
    (l : i<15*R) (e : i%5=Pitch.column q) :
    Tern.lamp (row (depth R) v b tail) (due (depth R) r+i)=
      (state v b r && decide (false=q)) := by
  have c : 0<Pitch.column q ∧ Pitch.column q<5 := by cases q <;> decide
  have d := afterInput (depth R) v b tail r (i-1) (by unfold depth;omega)
  rw [show i-1+1=i by omega] at d
  have a := observe (depth R) v b tail r i (by unfold depth;omega)
  have w := (a.2 _ d).1
  rw [a.1,if_neg (by omega),show i-1=Pitch.column q-1+5*(i/5) by omega,Pitch.select] at w
  exact w

theorem exactPulse {Q : Type} {p : Counter.Program Q} (c : Pitch.Code Q)
    (v b : Bool) (tail : Row) (r : Nat) (t : Triad.Token Q) (i : Nat) (q : Bool)
    (d : Pitch.scheduled p c t q i) :
    Tern.lamp (row (depth c.size) v b tail) (due (depth c.size) r+i)=
      (state v b r && decide (false=q)) := by
  obtain ⟨j,a,l,rfl⟩ := d
  have e : j<(Triad.emit p q t).length := by
    apply Nat.lt_of_not_ge
    intro g
    rw [List.getElem?_eq_none g] at l
    contradiction
  have := Triad.limit p q t
  exact tag _ c.large _ _ _ _ _ _ (Pitch.bounded _ _ (by omega) _) (Pitch.aligned ..)

end Rule30.DrumPitch
