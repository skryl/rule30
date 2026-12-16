import Rule30.ForwardLoomBraidBell110LinkData

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

open Plan.Packed (ones)
open Cert (asOps spacer)
open Holly.Home (beat)

def trace (p : Bool) := if p then traceStop else track
def inlet (p : Bool) := if p then crestStop else crestRow
def outlet (p : Bool) := if p then returnStop else returnRow
def finale (p : Bool) := [command p,Bell110.send] ++ pre
def mismatch (p : Bool) : Nat → Nat
  | 0 => 0
  | j+1 => mismatch p j |||
      ((trace p>>>j) ^^^ (if (350:Nat).testBit j then ones 10079 else 0))

set_option maxRecDepth 24000
set_option maxHeartbeats 50000000

theorem postVerified (p : Bool) :
    Cert.check (finale p) 1913 1029 (outlet p) (trace p>>>10055)=true := by
  cases p
  · exact postOk
  decide +kernel

theorem edgeVerified (p : Bool) :
    Cert.fence edge 1911 (outlet p) 8169 1910 (inlet p) (trace p>>>9174) 881=true := by
  cases p
  · exact edgeOk
  decide +kernel

theorem endsLocal : ∀p : Bool,∀i : Fin 12,
    (trace p).testBit (9162+i.val)=beat 1 (8157+i.val) := by decide +kernel

theorem mask (p : Bool) : agree 10079 (mismatch p 13) (ones 10079)=true := by
  cases p <;> decide +kernel

theorem absent (p : Bool) (i : Nat) (l : i<10079) : ¬Matches (trace p).testBit i := by
  intro h
  have z (n : Nat) (u : n≤13) : (mismatch p n).testBit i=false := by
    induction n with
    | zero => simp [mismatch]
    | succ n ih =>
      have a := h ⟨n,by omega⟩
      change (trace p).testBit (i+n)=(350:Nat).testBit n at a
      rw [mismatch,Nat.testBit_or,ih (by omega),Nat.testBit_xor,
        Nat.testBit_shiftRight,Nat.add_comm n,a]
      split <;> simp [*,l]
  have b := congrArg (fun v : Nat => v.testBit i) (beq_iff_eq.mp (mask p))
  simp [Nat.testBit_and,l,z 13 (by decide)] at b

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
