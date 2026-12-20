import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowHalfContact

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One untouched literal at the input to a four- or six-state rotation. Start one tick into its fixed preparation, then evolve without interventions.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

namespace Flow

namespace Half

theorem literal (p : Prefix w n) (o : Op) (b c : Bool) (s : Tape) :
    steps (w (load (o.stock b s))) 1 =
      RingScan.replace (steps (w (load (o.stock c s))) 1) (n+1571) b := by
  rw [Wiring.flatten,Wiring.flatten]
  exact Wiring.switchContact (p.thenDo Wiring.shoulderSize) b c _

theorem exchangePin (p : Prefix w n) (b c : Bool) (s : Tape) :
    steps (w (exchange b s)) 1 =
      RingScan.replace (steps (w (exchange c s)) 1) (n+1571) b :=
  literal p (inc true) b c _

theorem selectPin (p : Prefix w n) (b c : Bool) (s : Tape) :
    steps (w (select b s)) 1 =
      RingScan.replace (steps (w (select c s)) 1) (n+1571) b :=
  literal p (inc true) b c _

def start (w : Tape → Tape) (n : Nat) (s : Tape) (b : Bool) : Tape :=
  RingScan.replace (steps (w (select false s)) 1) (n+1571) b

theorem rotateLive (p : Prefix w n) (hi : i≤5) (hn : 2≤n)
    (h : ∀ u, Running (w u) n i false) (s : Tape) (b : Bool) :
    Running (steps (start w n s b) 11314) (n+16510) (rotate i b) false ∧
      drop (steps (start w n s b) 11314) (n+16510)=s := by
  rw [start,←selectPin p,←steps_add]
  exact turn hi hn (h _) (p.endAt _)

end Half

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
