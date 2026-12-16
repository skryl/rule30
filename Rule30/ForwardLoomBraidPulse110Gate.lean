import Rule30.ForwardLoomBraidBeam110Feed

/-! A closed three-bit recurrence. No command supplies a payload.
The normal step has three outputs given by truth tables 42, 59, 110.
A second command changes the next phase only on a particular input
from the four-state orbit. -/
namespace Rule30.ForwardLoom.Braid.Pulse110
open Routing (Op)
open Packet (Has evolve agree)
open Plan.Packed (join)
open Trio (laneRun flat free reflect after append broadcast choices)
open Scan (rule110)

structure Data where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq

def Data.index (s : Data) := 4*s.a.toNat+2*s.b.toNat+s.c.toNat
def stored (s : Data) := 128*s.a.toNat+32*s.b.toNat+16*s.c.toNat
def Holds (x : Row) (s : Data) := Has x 0 8 (stored s)
def bits (arm : Bool) := if arm then 5244898 else 8080241
def op (arm : Bool) : Op := ⟨18,27,bits arm,14⟩
def step (arm : Bool) (s : Data) : Data :=
  if arm then ⟨(58:Nat).testBit s.index,(42:Nat).testBit s.index,(111:Nat).testBit s.index⟩
  else ⟨(42:Nat).testBit s.index,(59:Nat).testBit s.index,rule110 s.a s.b s.c⟩

set_option maxHeartbeats 10000000
set_option maxRecDepth 15000

def test (q x y : Nat) : Bool := agree (512*8)
  (laneRun 512 (join 512 27 (flat 512 q 27) (join 512 8 (flat 512 x 8) (free 512 9))) 18)
  (flat 512 y 8)

theorem safe (arm : Bool) : (op arm).Safe := by
  have h : ∀v : Bool,∀i : Fin 2,∀j : Fin 512,(op v).guard i.val j.val=true :=
    by decide +kernel
  exact ⟨by change 14≤18;decide,by change 27≤28;decide,h arm⟩

theorem parallel : ∀u a b c : Bool,
    test (bits u) (stored ⟨a,b,c⟩) (stored (step u ⟨a,b,c⟩))=true := by
  decide +kernel

theorem table (u : Bool) (s : Data) (e : Fin 512) :
    Relay.test (op u) 8 8 (stored s) (stored (step u s)) e.val=true := by
  exact reflect e.isLt (after (append e.isLt (broadcast e.isLt (n:=27) (x:=bits u))
    (append e.isLt (broadcast e.isLt (n:=8) (x:=stored s)) (choices e.isLt (k:=9)))) 18)
    (parallel u s.a s.b s.c)

end Rule30.ForwardLoom.Braid.Pulse110
