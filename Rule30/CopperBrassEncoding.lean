import Rule30.CopperBrassPrice
import Rule30.PacketSpatialEncode

/-! For each finite pulse prefix, explicitly compute a finite western period. The same background can then carry different literal tapes. The period may depend on the prefix. -/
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

open Diagonal.Packets

def shorten (u : Nat → Bool) (k : Nat) := fun i => if i<k then u i else false

def rail (u : Nat → Bool) (k : Nat) : Supply where
  bits := shorten u k
  delays := fun _ => k
  spaces := by
    intro _ i h _
    exact if_neg (Nat.not_lt_of_le h)

def seedAt (u : Nat → Bool) (k : Nat) := Alto.seed (shorten u k)
def lengthAt (k : Nat) := 524288*(k+1)

theorem suffix (u : Nat → Bool) (k : Nat) :
    Spatial.Determined (seedAt u k) (-1-↑(lengthAt k)) (2*lengthAt k) := by
  let x := seedAt u k
  have b : Alto.ready x (shorten u k) (Meter.slot 0) := begins _
  obtain ⟨_,z⟩ := returns b (k+1)
  obtain ⟨_,w⟩ := returns b k
  have e : later (shorten u k) (k+1)=later (shorten u k) k := by
    funext i
    rw [later,later,shorten,shorten,if_neg (by omega),if_neg (by omega)]
  apply Spatial.determines (d:=524288) (by decide)
    (t:=lengthAt k) (s:=524288*k) (by unfold lengthAt;omega)
  intro r l
  change frame x (k+1) (r+↑(524288*(k+1)))=frame x k (r+524288+↑(524288*k))
  unfold lengthAt at l
  rw [z.base _ (by omega),w.base _ (by omega),e,
    show r+524288+↑(524288*k)=r+↑(524288*(k+1)) by omega]

variable (u : Nat → Bool) (k : Nat) (p : CTS.Program) (w : Word)

def vary (r : Row) (n z : Nat) (m : Word → Nat) (f : Word → Row) : Encoding where
  left := (Spatial.encode r n z 0 f).left
  right := (Spatial.encode r n z 0 f).right
  start := (Spatial.encode r n z 0 f).start
  data v := (Spatial.encode r n z (m v) f).data v

theorem vary_row (r : Row) (n z : Nat) (m : Word → Nat) (f : Word → Row) :
    (vary r n z m f).row w=(Spatial.encode r n z (m w) f).row w := rfl

def installation := vary (seedAt u k) (lengthAt k) (2*lengthAt k)
    (fun v => 11+Alto.size p v) (fun v => Alto.board p v (shorten u k))

theorem installed : (installation u k p).row w=Alto.board p w (shorten u k) := by
  rw [installation,vary_row]
  apply (suffix u k).encoded
  · intro i hi
    exact ((western p w (shorten u k)).base _ hi).trans ((begins _).base _ hi).symm
  intro i hi
  exact beyond p w _ i (by omega)

theorem length_bound :
    ((installation u k p).data w).length+(installation u k p).left.bits.length≤
      lengthAt k+(11+Alto.size p w)+2^(2*lengthAt k) :=
  Spatial.budget (seedAt u k) (lengthAt k) (2*lengthAt k) (11+Alto.size p w)
    (fun v => Alto.board p v (shorten u k)) w

end Rule30.Copper.Brass
