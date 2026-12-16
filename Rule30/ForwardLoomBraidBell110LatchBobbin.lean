import Rule30.ForwardLoomBraidBell110LatchSource
import Rule30.ForwardLoomBraidBell110BobbinCollision

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)
open Rule30.ForwardLoom.Bobbin

def trial (b : Bool) := board (Port.encoded (Port.pair b))

theorem trialBits (b : Bool) : trial b=board (literal (Port.packed b)) := by
  funext i
  rw [trial,board,board]
  split
  · rfl
  split
  · rfl
  rw [literal,Port.bits,Int.toNat_of_nonneg (by omega)]

theorem trialBoth (b : Bool) :
    Has (run (trial b) 10055) 8 6 45 ∧ Disarms (trial b) 0 := by
  rw [trialBits]
  have s : Silent (board (literal (Port.packed b))) 0 := fun _ l => by omega
  have g : agree 6 (aperture (Port.packed b) 0>>>2) 45=true := by
    have a := beq_iff_eq.mp (Port.checked b)
    rw [aperture,arg]
    apply beq_iff_eq.mpr
    exact (show ∀u,u &&& 255=182 → (u>>>2) &&& 63=45 from fun u h => by
      have v : (u &&& 255)>>>2=(u>>>2) &&& 63 := by
        apply Nat.eq_of_testBit_eq
        intro i
        have z : (255:Nat).testBit (2+i)=(63:Nat).testBit i := by
          rw [←Nat.testBit_shiftRight]
          rfl
        rw [Nat.testBit_shiftRight,Nat.testBit_and,Nat.testBit_and,z,Nat.testBit_shiftRight]
      rw [←v,h]
      rfl) _ a
  have z := sampleExact (u:=45) (v:=Port.packed b) (k:=0) (by decide) s g
  rw [show code 45=.sleep by decide] at z
  exact ⟨z.1,s,z.2⟩

theorem trialQuiet (b : Bool) (t : Nat) :
    ¬mark (trial b) t ∧ ¬alarm (trial b) t :=
  (initial _).noSignal (trialBoth b).2 t

theorem missed : Port.drains (Port.pair false) ∧ ¬∃t,alarm (trial false) t :=
  ⟨(Port.pairStatus false).mpr rfl,fun ⟨t,h⟩ => (trialQuiet false t).2 h⟩

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
