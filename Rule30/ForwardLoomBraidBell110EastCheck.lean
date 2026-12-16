import Rule30.ForwardLoomBraidBell110EastData

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

open Plan.Packed (ones)
open Holly.Home (beat)
open Cert (asOps spacer)

set_option maxRecDepth 24000
set_option maxHeartbeats 50000000

def pre := [Bell110.receive,outward] ++ asOps Holly.Home.send ++ [spacer]
def post := [op,Bell110.send] ++ pre

theorem preOk : Cert.check pre 1874 1005 beginRow track=true := by decide +kernel

theorem postOk : Cert.check post 1913 1029 returnRow (track>>>10055)=true := by
  decide +kernel

theorem edgeOk : Cert.fence edge 1911 returnRow 8169 1910 crestRow (track>>>9174) 881=true := by
  decide +kernel

theorem ends : ∀i : Fin 12,∀b : Bool,
    track.testBit (1005+i.val)=beat (kind b) i.val ∧
    track.testBit (9162+i.val)=beat (kind true) (8157+i.val) := by decide +kernel

def mismatch : Nat → Nat
  | 0 => 0
  | j+1 => mismatch j |||
      ((track>>>j) ^^^ (if (350:Nat).testBit j then ones 10079 else 0))

theorem mask : agree 10079 (mismatch 13) (ones 10079)=true := by decide +kernel

theorem clear (i : Nat) (l : i<10079) : ¬Matches track.testBit i := by
  intro h
  have z (n : Nat) (u : n≤13) : (mismatch n).testBit i=false := by
    induction n with
    | zero => simp [mismatch]
    | succ n ih =>
      have a := h ⟨n,by omega⟩
      change track.testBit (i+n)=(350:Nat).testBit n at a
      rw [mismatch,Nat.testBit_or,ih (by omega),Nat.testBit_xor,
        Nat.testBit_shiftRight,Nat.add_comm n,a]
      split <;> simp [*,l]
  have b := congrArg (fun v : Nat => v.testBit i) (beq_iff_eq.mp mask)
  simp [Nat.testBit_and,l,z 13 (by decide)] at b

end Rule30.ForwardLoom.Braid.Bell110Dock.East
