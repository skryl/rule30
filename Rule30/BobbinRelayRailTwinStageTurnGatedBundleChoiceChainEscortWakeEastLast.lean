import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeEastVanish

/-!
For an east-bounded row the actual rightmost high advances one site per tick. In the translated frame it moves east by W per epoch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Wake
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace East
open Rule30.TrackFront.Wake (Tile Key mass trim margin)

variable {M : Machine} {x : Row} {G i : Nat} {a e b : Int}

def Last (x : Row) (e : Int) := x e=true ∧ ∀z>e,x z=false

theorem unique (f : Last x a) (g : Last x b) : a=b := by
  rcases Int.lt_trichotomy a b with l|l|l
  · have y := f.2 _ l
    rw [g.1] at y
    contradiction
  · exact l
  have y := g.2 _ l
  rw [f.1] at y
  contradiction

theorem progresses (l : Last x e) (t : Nat) : Last (Rule30.run x t) (e+↑t) := by
  induction t with
  | zero => simpa [Rule30.run] using l
  | succ t ih =>
    rw [Rule30.run,Last]
    constructor
    · rw [Rule30.step,show e+↑(t+1:Nat)-1=e+↑t by omega,ih.1,ih.2 _ (by omega),ih.2 _ (by omega)]
      rfl
    intro j r
    rw [Rule30.step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem endAt (l : Last x e) (G d i k : Nat) :
    Last (row x G d i k) (e+↑(length G d*k)) := by
  have t := progresses l (axis G d i k).1
  dsimp only [Last,row,Flow.Relay.move,Flow.view]
  rw [(frame ..).2]
  constructor
  · rw [show e+↑(length G d*k)+↑(axis G d i k).1-↑(length G d*k)=
      e+↑(axis G d i k).1 by omega,t.1]
  intro j r
  exact t.2 _ (by omega)

def initialEnd (d i : Nat) := 12186+2932*Flow.length (d*i)
def address (G d i k : Nat) := initialEnd d i+length G d*k

private theorem stays (x : RingScan.Tape) (k : Nat) : RingScan.steps x k 0=x 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [RingScan.steps,RingScan.push,ih]

theorem originEnd (M : Machine) (G i : Nat) :
    Last (Spine.rowAt M G i) (↑(initialEnd M.d i)) := by
  refine ⟨?_,Balanced.east M G (M.d*i)⟩
  have t := Balanced.literal M G (M.d*i) 0
    (by unfold Flow.extent Reread.depthAt;omega)
  rw [show (↑(Flow.extent (M.d*i)+407:Nat):Int)-↑(0:Nat)=↑(initialEnd M.d i)
    by unfold Flow.extent Reread.depthAt Turn.last Stage.ray initialEnd;omega] at t
  rw [Spine.rowAt,t,Flow.dataWord,stays,Reread.source,stays]
  rfl

theorem endpoint (M : Machine) (G i k : Nat) :
    Last (row (Spine.rowAt M G i) G M.d (M.d*i) k) (↑(address G M.d i k)) := by
  rw [address,Int.natCast_add]
  exact endAt (originEnd M G i) G M.d (M.d*i) k

end East

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
