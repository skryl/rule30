import Rule30.DoubleRelayGuardTape
import Rule30.TwoFiveGuarded

/-! An unrestricted signed digit can be mixed with other guarded operations. -/
namespace Rule30.Two.Feedback.Five.OutPort
open Routing.Op

theorem rewindPins {x y : Row} {k : Nat} (n : Nat) (a : Pins x k y) :
    Pins (rewind n x) k (rewind n y) := by
  intro i lo hi
  exact preserve (secure n) a (i-2) (by unfold back;simp;omega) (by omega)

theorem shieldPins {x y : Row} {k : Nat} (a : Pins x k y) : Pins (shield x) k (shield y) :=
  rewindPins _ (rewindPins _ a)

theorem loadPins {x y : Row} {k : Nat} (d : Digit) (a : Pins x k y) :
    Pins (load d x) (22+k) (load d y) := preserve (safe d) (shieldPins a)

def Seen (d : Digit) (x : Row) : Prop :=
  opened x=d.val ∧ digit (close x)=minus d (x 0) ∧ close x 4=sign d (x 0) ∧
    changed x 0=(!close x 4) ∧ changed x 1=true

theorem seen {x y : Row} {d : Digit} (a : LeftEq x (load d y)) (g : x 1=true) : Seen d x := by
  obtain ⟨l,f,r⟩ := write a g
  obtain ⟨_,u,e⟩ := r.flip.send
  exact ⟨l,f,r.high,by rw [r.high];exact u,e⟩

theorem afterStep (x : Row) : Guarded.after x 13 22=step x := by
  funext i
  unfold Guarded.after Rotor.Front.shift Ruler.frame step
  congr 1;omega

def tile (d : Digit) : Guarded.Tile where
  ticks := 13
  cells := 22
  pos := by decide
  act := sign d
  make := load d
  Observed := Seen d
  preserve := loadPins d
  send := by
    intro x y a g
    change Seen d x ∧ LeftEq (Guarded.after x 13 22) _ ∧ Guarded.after x 13 22 0=_ ∧
      Guarded.after x 13 22 1=true
    rw [afterStep]
    exact ⟨seen a g,sendDigit a g⟩

end Rule30.Two.Feedback.Five.OutPort
