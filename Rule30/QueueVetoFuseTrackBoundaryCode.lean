import Rule30.QueueVetoFuseTrackBoundary

/-! A later Flare strip forces the original periodic western
exterior all the way to the start of the finite patch. Hence the
rank bound can be computed from the encoding without knowing
whether any receiver will ever be ready. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same inspect interior)
open Queue.Flare.Mill (slide slideRun)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 8192
set_option Elab.async false
namespace Boundary
open Queue.Flare (bit)

variable {e : Encoding} {w : Word} {a p : Int}

private theorem repeatLeft (e : Encoding) (w : Word) (i : Int) (l : i<e.start w)
    (n : Nat) :
    e.row w i=e.row w (i-143*↑(e.left.bits.length*n:Nat)) := by
  let d := e.left.bits.length*n
  have z : 143*d=e.left.bits.length*(143*n) := by
    unfold d;rw [Nat.mul_left_comm]
  rw [Encoding.row,Encoding.row,if_pos l,if_pos (by omega),
    show (e.start w-(i-143*↑(e.left.bits.length*n:Nat))-1).toNat=
      (e.start w-i-1).toNat+143*d by unfold d;omega,z]
  simp only [Period.read,Nat.add_mul_mod_self_left]

theorem extend (g : Base (e.row w) a p) :
    Base (e.row w) (e.start w) (p+(e.start w-a)) := by
  intro i l
  let n := (i-a).toNat+1
  have z : n≤e.left.bits.length*n := Nat.le_mul_of_pos_left _ e.left.positive
  rw [repeatLeft e w i l n,g _ (by unfold n at *;omega)]
  exact Queue.Flare.same (by omega)

def bound (c : Clock) (start : Int) := c.d-start+31*↑(c.P*c.E:Nat)+4

theorem limited {c : Clock} (u : c.x=e.row w) (n j : Nat) (l : 2^(j+1)∣c.E+n)
    (b : Blank (c.row n) (c.tap (j+1))) {s : Int} {t : Nat}
    (g : Base (run c.x t) s p) :
    ↑j≤bound c (e.start w) := by
  have z := Queue.Flare.Back.past g
  rw [u] at z
  have y := extend z
  rw [←u] at y
  exact rank c y n j l b

theorem face {c : Clock} (u : c.x=e.row w) (n j : Nat) (l : 2^(j+1)∣c.E+n)
    (g : Face (run c.x (c.P*n)) (c.tap (j+1)+↑(c.P*n:Nat))) :
    ↑j≤bound c (e.start w) := by
  apply limited u n j l _ g.1
  intro i a b
  rw [Clock.row,frame]
  exact g.2 _ (by omega) (by omega)

end Boundary
end Rule30.QueueVeto.FuseTrack
