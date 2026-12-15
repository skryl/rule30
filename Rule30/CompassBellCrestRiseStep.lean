import Rule30.CompassBellCrestRiseRank

/-!
Two small identities hold for every unmarked appendant.
The next signed rank is floor(5r/2), and the next phase is
determined by its parity.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
open Pulse (Word)
open Plan (Target)
open Aligned (colours)

def amount (q : target.Phase) := (5*delta q+↑(q.val/3))/2

private theorem residues (q : target.Phase) (v : q≠target.mark) (p : Bool) :
    let u := target.prog.rules q
    rank (phase p) u=amount q ∧
      Aligned.shift target (phase p) u.length=
        phase (if amount q%2=1 then !p else p) := by
  revert p v q
  decide +kernel

theorem calibrated (q : target.Phase) (r : Int) (g : Good q r) :
    scale (r+delta q)=scale r+amount q := by
  unfold Good at g
  unfold scale amount
  omega

private theorem toggle (x y : Int) :
    phase (if y%2=1 then !(decide (x%2=1)) else decide (x%2=1))=lane (x+y) := by
  unfold lane
  apply congrArg phase
  apply Bool.eq_iff_iff.mpr
  split <;> simp <;> omega

theorem offset (q : target.Phase) (r : Int) (g : Good q r) (v : q≠target.mark) :
    let u := target.prog.rules q
    scale r + rank (lane (scale r)) u=scale (r+delta q) ∧
    Aligned.shift target (lane (scale r)) u.length=lane (scale (r+delta q)) := by
  have t := residues q v (decide (scale r%2=1))
  dsimp only at t ⊢
  rw [calibrated q r g]
  exact ⟨congrArg _ t.1,t.2.trans (toggle _ _)⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
