import Rule30.Quad.ParityMediate

/-!
Two cells four and three ticks after the receiving boundary are
direct copies of the previous read, one inverted. For either carrier
the later copy has the power to suppress any positive read. With the
true carrier, changing the earlier copy forces a positive outcome.
-/
namespace Rule30.Quad.Carry
open Parity.Choice (perm)
open Motion (scan)
open Center.Cycle (mask)
open Center.Masks (zeroes full repeatBlock)
open ReturnMemory (outgoing)

def begin3 := Motion.words 3 5 0
def begin4 := Motion.words 4 5 0
def middle := Motion.words 1 0 0
def end31 := Motion.words 31 0x7e017fff 0x1f00000
def end32 := Motion.words 32 0xfc02fffe 0x3e00000
def output := Adapter.entry (Compact.driver.run Compact.plan)

def rail (n k : Nat) (b : Bool) :=
  if b then full n ^^^ zeroes n k else zeroes n k

def accept (n : Nat) (b : Bool) := scan n (mask n false b) end31
def force (n : Nat) := perm n 0 (accept n false)
def suppress (n : Nat) := accept n false ||| force n

def widened := repeatBlock 8192 (outgoing true) 4

def write (n : Nat) := rail n 0 false &&& accept n true &&& force n

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

theorem rails (b : Bool) :
    outgoing b &&& scan 13 (rail 13 2 b &&&
      scan 13 (rail 13 0 (!b)) middle) begin3=outgoing b :=
  by decide +revert +kernel

theorem positive (b : Bool) :
    outgoing b &&& scan 13 (suppress 13) begin4=outgoing b :=
  by decide +revert +kernel

theorem force_true :
    outgoing true &&& scan 13 (force 13) begin4=outgoing true :=
  by decide +kernel

theorem dispatch :
    widened &&& scan 17 (perm 17 2 (scan 17 (write 17) middle)) begin3=widened :=
  by decide +kernel

end Rule30.Quad.Carry
