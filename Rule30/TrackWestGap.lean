import Rule30.TrackWestContact

namespace Rule30.TrackSignal.West
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock raw shape)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Track (machine Approaches boundary Ends)
open Track.Timing (ten warning)
open Span (clock stride picture)

/-! A blank interval to the east sustains the link. -/
def Gap (x : Row) (i : Int) (n : Nat) :=
  ∀z,i<z → z≤i+↑n → x z=false

theorem next {x : Row} {i : Int} {n : Nat} (h : Gap x i (n+2)) :
    frame x 1 i=x i ∧ Gap (frame x 1) i n := by
  constructor
  · change localRule (x (i+1-1)) (x (i+1)) (x (i+1+1))=_
    rw [show i+1-1=i by omega,h (i+1) (by omega) (by omega),
      h (i+1+1) (by omega) (by omega)]
    simp [localRule]
  intro z l r
  change localRule (x (z+1-1)) (x (z+1)) (x (z+1+1))=_
  rw [h (z+1-1) (by omega) (by omega),h (z+1) (by omega) (by omega),
    h (z+1+1) (by omega) (by omega)]
  rfl

theorem carry (x : Row) (i : Int) (t : Nat) {n : Nat} (h : Gap x i (n+2*t)) :
    frame x t i=x i ∧ Gap (frame x t) i n := by
  induction t generalizing x with
  | zero => rw [Ruler.origin];exact ⟨rfl,h⟩
  | succ t ih =>
    rw [Nat.mul_succ,←Nat.add_assoc] at h
    rw [Nat.add_comm,Ruler.add]
    obtain ⟨v,a⟩ := next h
    obtain ⟨l,e⟩ := ih _ a
    exact ⟨l.trans v,e⟩

theorem window {x : Row} {i : Int} {t : Nat} (h : Gap x i (2+2*t)) :
    PairHit (frame x t) i ↔ x i=true := by
  obtain ⟨g,f⟩ := carry _ _ _ h
  rw [←g]
  exact (pair _ _ (f _ (by omega) (by omega)) (f _ (by omega) (by omega))).1

end Rule30.TrackSignal.West
