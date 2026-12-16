import Rule30.MovingReelSpool

/-!
The four-cell alarm is another copy of each stream bit. The entire
initial installation has one fixed exterior on both sides.
-/
namespace Rule30.MovingReel.Spool
open DoubleRelay.Bobbin.Track (Alphabet)
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race (periodic)
open Rotor.Front.Pair.Compass.Queue.Flare (lit Base bit)
open Nine (train atPin)
open Gauge (base)
open Horn (Live)

variable {α : Type} (a : Alphabet α)
variable {w : Frames α} {y z : Row} {i j : Nat}

theorem alarm (w : Frames α) (i : Nat) (l : j<width a) :
    lit (run (row a w) (88*(width a*i+j)+22)) ↔ value a w[i]?.join j=true := by
  rw [row,Nine.allTimes (w:=bits a w) (.inl rfl),←atBit a w i l]
  constructor
  · rintro ⟨k,h,p⟩
    rwa [show width a*i+j=k by omega]
  intro h;exact ⟨_,h,rfl⟩

theorem returns {u : Word} (f : Live z (train u)) : Live (run z (88*u.length)) base := by
  induction u generalizing z with
  | nil => exact f
  | cons b u ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add]
    exact ih (Nine.deliver (b:=b) (y:=train u) f (Nine.loaded _))

def edge (n : Nat) : Int := -17-2816*↑(width a*n)

theorem finite (w : Frames α) (j : Int) (l : j<edge a w.length ∨ -17<j) :
    row a w j=bit (246+j) := by
  rcases l with l|l
  · have g : Live (run (row a w) (88*(width a*w.length))) base := by
      rw [←span];exact returns (.inl rfl)
    have f : Base (run (row a w) (88*(width a*w.length))) (-17) (246-17) := by
      intro i h
      rw [g.low _ (by omega),base,periodic]
      exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
    rw [Rotor.Front.Pair.Compass.Queue.Flare.Back.past f j (by unfold edge at l;omega)]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  rw [row,(Nine.loaded _).top l,base,periodic]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)

end Rule30.MovingReel.Spool
