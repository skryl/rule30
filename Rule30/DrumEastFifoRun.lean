import Rule30.DrumEastFifoPulse
import Rule30.DrumEastDual

/-! Two independently loaded bits return in order. The second pickup
hands off to the ordinary Carry interface under every future policy. -/
namespace Rule30.DrumEast.Fifo
open DrumMirror.Rail (Held copies check Bounds code)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
open DrumPitch
open DrumMirror.Rail (shift shifted)
open Dual (firstBlock)

variable (p : Carry.Policy) (n m : Nat) (a b : Bool) (tail : Row)

def layout (p : Carry.Policy) (n m : Nat) (a b : Bool) (tail : Row) :=
  Dual.raw p n (route m) 650 (start a b) tail
def row (p : Carry.Policy) (n m : Nat) (a b : Bool) (tail : Row) :=
  shift (layout p n m a b tail) (-12)

theorem installed (r : Nat) :
    Held (layout p n m a b tail) (route m++Carry.tape p n 0 r) 650 (start a b) :=
  Dual.supply p n tail _ _ _ _

theorem inputs : row p n m a b tail 209=a ∧ row p n m a b tail 219=b :=
  selected a b

theorem only (u v : Bool) (i : Int) (h : i≠209) (k : i≠219) :
    row p n m a b tail i=row p n m u v tail i := by
  simp only [row,shift,layout,Dual.raw]
  split
  · rfl
  split
  · exact (isolated a b _ (by omega) (by omega)).trans
      (isolated u v _ (by omega) (by omega)).symm
  rfl

theorem exterior (i : Int) (h : 638≤i) : row p n m a b tail i=tail i := by
  rw [row,shift,layout,Dual.raw,if_neg (by omega),if_neg (by omega),show i- -12-12=i by omega]

theorem onFirst :
    Packet.Has (Carry.stage (row p n m a b tail) (firstBlock m)) 0 640 (middle a b) := by
  have e := installed p n m a b tail 0
  rw [route,List.append_assoc] at e
  rw [row,Dual.coordinates]
  exact (waiting e).data

theorem firstFeed :
    Packet.Has (Carry.stage (row p n m a b tail) (firstBlock m)) 0 20 (Carry.feed true a) := by
  have u := (onFirst p n m a b tail).replace (by decide) (display a b).1
  have g : 975945+2048*a.toNat=Carry.feed true a := by cases a <;> rfl
  rw [g] at u
  exact u

theorem onRay :
    Packet.Has (Carry.stage (row p n m a b tail) (crossing m)) 0 180 (pulse b) := by
  rw [row,Dual.coordinates]
  exact (merged (installed p n m a b tail 0)).data

theorem fromRay (f : Bool) :
    Carry.Live p n 0 (Carry.stepBy (rewrite (Carry.stage (row p n m a b tail)
      (crossing m)) f) 7) true (xor b f) := by
  intro r
  have e := receive (merged (installed p n m a b tail r)) f
  have g (d : Bool) : 975945+2048*d.toNat=Carry.feed true d := by cases d <;> rfl
  rw [g] at e
  rw [row,Dual.coordinates]
  exact e

theorem live :
    Carry.Live p n 0 (Carry.stage (row p n m a b tail) (entry m)) true b := by
  rw [entry,Connect.stage_add]
  have e := fromRay p n m a b tail false
  simpa [rewrite] using e

theorem pins :
    let x := row p n m a b tail
    Penta.Tern.pin x (firstBlock m)=a ∧ Penta.Tern.pin x (entry m)=b ∧
    Penta.Tern.holds x (firstBlock m) (Penta.Tern.phase true) ∧
    Penta.Tern.holds x (entry m) (Penta.Tern.phase true) := by
  dsimp only
  rw [← Carry.pinAt,← Carry.pinAt,Carry.display,Carry.display]
  have u := firstFeed p n m a b tail
  have v := live p n m a b tail
  exact ⟨(u 11 (by decide)).symm.trans (Carry.feedBit true a),v.arrival,
    Carry.phaseIn (b:=a) u,v.packet⟩

end Rule30.DrumEast.Fifo
