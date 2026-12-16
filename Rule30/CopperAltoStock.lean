import Rule30.CopperSoloResult

/-! An infinite sequence of control bits can be built into the western half-line at tick zero. Each prefix occupies exactly 524288 sites per bit. No assertion of periodicity is made for this supply. -/
namespace Rule30.Copper.Alto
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
variable {u v' : Nat → Bool} {m : Meter.Slot} {x y : Row}

def later (u : Nat → Bool) (k : Nat) : Nat → Bool := fun j => u (k+j)

def load (p : Bool) (y : Row) : Row := Meter.setPin (Meter.block y) p

theorem load_same {z : Int} (p : Bool) (l : z<0)
    (a : ∀r : Int,z+524288≤r → r<0 → x r=y r) : load p x z=load p y z := by
  rw [load,load,Meter.setPin,Meter.setPin,Meter.blockSame l a]

theorem enter (y : Row) (p : Bool) : load p y (-3)= !p := by rw [load,Meter.setPin,if_pos rfl]

def prefixRows (u : Nat → Bool) : Nat → Row
  | 0 => fun _ => false
  | n+1 => load (u 0) (prefixRows (later u 1) n)

def stock (u : Nat → Bool) : Row := fun j =>
  if j<0 then prefixRows u ((-j).toNat/524288+1) j else false

theorem same_prefix (u : Nat → Bool) (n m : Nat) (j : Int) (l : j<0)
    (a : -j≤524288*↑n) (b : -j≤524288*↑m) :
    prefixRows u n j=prefixRows u m j := by
  induction n generalizing u m j with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [prefixRows,prefixRows]
      apply load_same _ l
      intro k p q
      exact ih _ _ k q (by omega) (by omega)

theorem fixed (u : Nat → Bool) : LeftEq (stock u) (load (u 0) (stock (later u 1))) := by
  intro i hi
  rw [stock,if_pos hi,prefixRows]
  apply load_same _ hi
  intro k l q
  rw [stock,if_pos q]
  exact same_prefix _ _ _ _ q (by omega) (by omega)

theorem finite_prefix (u : Nat → Bool) (n : Nat) (j : Int) (l : j<0)
    (a : -j≤524288*↑n) : stock u j=prefixRows u n j := by
  rw [stock,if_pos l]
  exact same_prefix _ _ _ _ l (by omega) a

theorem step_tail (u : Nat → Bool) (k : Nat) :
    later (later u k) 1=later u (k+1) := by
  funext n
  rw [later,later,later,Nat.add_assoc]

theorem zero_tail (u : Nat → Bool) : later u 0=u := by
  funext n
  rw [later,Nat.zero_add]

def ready (x : Row) (u : Nat → Bool) (m : Meter.Slot) := Held x (stock u) (Meter.phase m)
def seed (u : Nat → Bool) : Row := HiddenTile.Holly.Home.Nine.place (stock u) (Meter.phase (Meter.slot 0))

theorem begins (u : Nat → Bool) : ready (seed u) u (Meter.slot 0) :=
  placed (stock u) (Meter.phase (Meter.slot 0))

theorem input (h : ready x u m) : x (-3)= !(u 0) :=
  (h.base.trans (fixed u) _ (by decide)).trans (enter _ _)

end Rule30.Copper.Alto
