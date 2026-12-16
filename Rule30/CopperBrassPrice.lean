import Rule30.CopperBrassGaps

/-! Even a finite startup or spatial shift cannot install the exact infinite high-only sequence with these local meter blocks on a row with periodic exteriors. -/
namespace Rule30.Copper.Brass
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}
open HiddenTile.Holly (Held width data batch)
open HiddenTile.Holly.Home.Nine (place placed)
open Routing.Op (LeftEq)
open HiddenTile.Birch (Exterior)
open Alto hiding step
open Track.Post
variable {u v' : Nat → Bool} {m : Meter.Slot} {x y : Row}

theorem exterior (e : Encoding) (w : Word) :
    Exterior (e.row w) (-e.start w).toNat e.left.bits.length := by
  apply Seam.back
  intro i l
  rw [Encoding.row,Encoding.row,if_pos (by omega),if_pos (by omega),Period.read,Period.read,
    show (e.start w-(i-↑e.left.bits.length)-1).toNat=
      (e.start w-i-1).toNat+e.left.bits.length by omega]
  exact congrArg e.left.bits.get (Fin.ext (Nat.add_mod_right _ _))

theorem price (e : Encoding) (w : Word) {b q n d : Nat} (g : follows (e.row w) u k)
    (z : n+d<k) (a : ∀i<d,u (n+i)=false) (h : u (n+d)=true)
    (l : Exterior idle b q) (t : 0<q) :
    524288*d+2<max ((-e.start w).toNat+524288*n) b+e.left.bits.length*q :=
  limit g z a h (exterior e w) l e.left.positive t

theorem cannot (h : Emitter P v H) (e : Encoding) (w : Word) :
    ¬traceOK (e.row w) (wireBits P v) :=
  fun g => impossible h g _ _ e.left.positive (exterior e w)

theorem no_tail (h : Emitter P v H) (e : Encoding) (w : Word) (t : Nat) (d : Int) :
    ¬traceOK (fun i => run (e.row w) t (i+d)) (wireBits P v) := by
  intro f
  have a := Seam.forward (exterior e w) t
  apply impossible h f ((-e.start w).toNat+t+d.toNat) _ e.left.positive
  apply Seam.back
  intro i l
  rw [show i-↑e.left.bits.length+d=i+d-↑e.left.bits.length by omega]
  exact Seam.whole a _ (by omega)

end Rule30.Copper.Brass
