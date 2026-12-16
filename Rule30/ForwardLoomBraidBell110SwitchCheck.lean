import Rule30.ForwardLoomBraidBell110SwitchData

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Switch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap stage allowed)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

open Holly (cmds operations)
open Cert (asOps spacer check)
open Plan.Packed (ones)

def script := Holly.Home.land ++ (operations (Holly.Home.control (lift previous))).flatMap cmds
def lead := script.take 727
def last := script.drop 727
def program (o : Cmd) :=
  asOps last ++ [op o,Bell110.send,Bell110.receive,outward] ++ asOps Holly.Home.send ++ [spacer]

def mismatch (o : Cmd) : Nat → Nat
  | 0 => 0
  | j+1 => mismatch o j |||
      ((notes o>>>j) ^^^ (if (350:Nat).testBit j then ones 1958 else 0))

set_option maxRecDepth 24000
set_option maxHeartbeats 60000000

theorem size : lead.length=727 := by decide +kernel

theorem verified (o : Cmd) : Cert.check (program o) 3285 1970 (strip o) (notes o)=true := by
  cases o <;> decide +kernel

theorem mask (o : Cmd) : agree 1958 (mismatch o 13) (ones 1958)=true := by
  cases o <;> decide +kernel

theorem clear (o : Cmd) (i : Nat) (l : i<1958) : ¬Matches (notes o).testBit i := by
  intro h
  have z (n : Nat) (u : n≤13) : (mismatch o n).testBit i=false := by
    induction n with
    | zero => simp [mismatch]
    | succ n ih =>
      have a := h ⟨n,by omega⟩
      change (notes o).testBit (i+n)=(350:Nat).testBit n at a
      rw [mismatch,Nat.testBit_or,ih (by omega),Nat.testBit_xor,
        Nat.testBit_shiftRight,Nat.add_comm n,a]
      split <;> simp [*,l]
  have b := congrArg (fun v : Nat => v.testBit i) (beq_iff_eq.mp (mask o))
  simp [Nat.testBit_and,l,z 13 (by decide)] at b

end Rule30.ForwardLoom.Braid.Bell110Dock.Switch
