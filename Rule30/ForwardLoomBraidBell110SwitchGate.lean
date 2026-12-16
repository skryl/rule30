import Rule30.ForwardLoomBraidBell110DockTrip

/-! Five commands, each changing just the return word. The
trip command raises one physical stop pin on the high state.
The other two running states continue. -/

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Switch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap stage allowed)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

open Plan.Packed (join)
open Bell110 (send tailBlock block)
open Trio (laneRun flat reflect after append broadcast)
open Holly (width data entry)

inductive Cmd where
  | hold | flip | turn | merge | trip
  deriving DecidableEq,Repr

def op : Cmd → Routing.Op
  | .hold => inward
  | .flip => ⟨12,17,84400,11⟩
  | .turn => ⟨12,17,71348,9⟩
  | .merge => ⟨12,17,72260,9⟩
  | .trip => ⟨12,17,64162,10⟩

def move : Cmd → Phase → Phase
  | .flip,.middle => .low
  | .flip,.low => .middle
  | .turn,.high => .middle
  | .turn,.middle => .low
  | .turn,.low => .high
  | .merge,.middle => .low
  | .trip,.high => .rise
  | _,s => s

def pick4 (a b c d : Nat) : Phase → Nat
  | .high => a
  | .rise => b
  | .middle => c
  | .low => d

def offer : Cmd → Phase → Nat
  | .hold => pick4 176 16 32 0
  | .flip => pick4 112 144 168 32
  | .turn => pick4 160 52 168 112
  | .merge => pick4 176 140 192 192
  | .trip => pick4 180 208 160 196

def count := pick4 9 9 8 8
def image := pick4 256 0 176 16

def check (x s b : Nat) (y : Nat) := agree (256*s)
  (laneRun 256 (join 256 26 (flat 256 send.bits 26)
    (join 256 8 (flat 256 x 8) (tailBlock 1 b))) 17) (flat 256 y s)

set_option maxHeartbeats 7000000
set_option maxRecDepth 16000

theorem safe (o : Cmd) : (op o).Safe := by
  cases o <;> exact ⟨by decide,by decide,by decide +kernel⟩

theorem input (o : Cmd) (s : Phase) : ∀e : Fin 64,
    Relay.test (op o) (width (entry (exitPort s))) 8
      (data (entry (exitPort s))) (offer o s) e.val=true := by
  cases o <;> cases s <;> decide +kernel

theorem output (o : Cmd) (s : Phase) : ∀e : Fin 2,
    check (offer o s) (count (move o s)) e.val (image (move o s))=true := by
  cases o <;> cases s <;> decide +kernel

theorem sent (o : Cmd) (s : Phase) (e : Fin 512) :
    Relay.test send 8 (count (move o s)) (offer o s) (image (move o s)) e.val=true := by
  have h : e.val%256<256 := by omega
  have w := after (append h (broadcast h (n:=26) (x:=send.bits))
    (append h (broadcast h (n:=8) (x:=offer o s)) (block 1 e.val))) 17
  have l : count (move o s)≤9 := by cases o <;> cases s <;> decide
  exact reflect h (fun i g => w i (by omega)) (output o s ⟨e.val/256,by omega⟩)

theorem sink (o : Cmd) : move o .rise=.rise := by cases o <;> rfl

end Rule30.ForwardLoom.Braid.Bell110Dock.Switch
