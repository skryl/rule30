import Rule30.ForwardLoomBraidChain110Reuse

/-! Two replaceable cells in a common twelve-cell station. The first
command mixes them at a physical latch. The second produces both a
Rule 110 answer and a separately usable second output. -/
namespace Rule30.ForwardLoom.Braid.Twin110
open Routing (Op)
open Packet (Has evolve agree)
open Plan.Packed (join)
open Scan (rule110)
open Chain110 (latch middle rewrite)

abbrev Data := Bool × Bool
def stored (s : Data) := 16+2048*s.1.toNat+128*s.2.toNat
def Holds (x : Row) (s : Data) := Has x 0 12 (stored s)

structure Mode where
  merge : Bool
  invert : Bool

def Mode.eval (m : Mode) (b c : Bool) := ((m.merge && b) || c) ^^ m.invert
def Mode.bits (m : Mode) (c : Bool) : Nat :=
  if m.merge then
    if m.invert then (if c then 128046439 else 88648857)
    else (if c then 128046513 else 88648790)
  else if m.invert then (if c then 121400224 else 97102752)
    else (if c then 121400185 else 97102713)

def last (m : Mode) (c : Bool) : Op := ⟨19,28,m.bits c,14⟩
def turn (m : Mode) (s : Data) (c : Bool) : Data :=
  (rule110 s.1 s.2 c, m.eval s.2 c)
def instruction (m : Mode) (c : Bool) (y : Row) := (middle true).load ((last m c).load y)

def mix (inv : Bool) : Op := ⟨16,24,if inv then 12241622 else 12241524,12⟩
def shift (inv : Bool) (s : Data) : Data := (s.2,(s.1 && s.2) ^^ inv)

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

theorem safeMix (inv : Bool) : (mix inv).Safe := by
  have h : ∀b : Bool,∀i : Fin 1,∀j : Fin 256,(mix b).guard i.val j.val=true :=
    by decide +kernel
  exact ⟨by change 12≤16;decide,by change 24≤24;decide,h inv⟩

theorem mixTable : ∀u a b : Bool,∀e : Fin 256,
    Relay.test (mix u) 12 12 (stored (a,b)) (stored (shift u (a,b))) e.val=true := by
  decide +kernel

theorem middleTable : ∀a b : Bool,∀e : Fin 64,
    Relay.test (middle true) 12 15 (stored (a,b)) (Chain110.latch a b) e.val=true := by
  decide +kernel

end Rule30.ForwardLoom.Braid.Twin110
