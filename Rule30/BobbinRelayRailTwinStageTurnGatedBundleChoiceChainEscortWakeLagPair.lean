import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagCourse
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFlashFast

/-! A path fixed at launch. The pair goes west seven cells every fifteen ticks. Its finite turning pattern is independent of all source data and all contact dates. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Chain.Escort.Wake.Lag
open Two.Residue (Machine)
open Balanced (Room Active)

open Flow.Paths (Point)
variable {M : Machine} {x : Row} {G d r N : Nat} {p : Point}

def sweep := lane 15 7 0
def listen (x : Row) (t : Nat) := viewAt x sweep t
def clip (x : Row) (t : Nat) : Tape := fun u => listen x (t+u)
def rangeAt (G d N : Nat) (f : Tape) := gap sweep f (length G d) N
def Span (p : Point) (r : Nat) := ∃n : Nat,p.1=15*n ∧ p.2=22*n+r

theorem pace : Walk sweep := path (by decide) (by decide) 0
theorem origin : sweep 0=408 := rfl
theorem schedule (u n : Nat) : sweep (15*n+u)=sweep u-↑(7*n:Nat) :=
  transport (by decide) 7 0 u n

theorem aligned (x : Row) (z : Span p r) :
    clip x p.1=viewAt (Flow.Relay.move x p) (fun t => sweep t+r) := by
  obtain ⟨n,l,b⟩ := z
  funext t
  dsimp only [clip,listen,viewAt,sample,Flow.Relay.move,Flow.view]
  rw [Flow.resumed,Flow.resumed,l,b,schedule,
    show sweep t+↑r+↑(15*n:Nat)-↑(22*n+r:Nat)=sweep t-↑(7*n:Nat) by omega,
    show sweep t+↑r+1+↑(15*n:Nat)-↑(22*n+r:Nat)=sweep t-↑(7*n:Nat)+1 by omega]

theorem measuredAt (h : Room M G) (f : Active (Flow.Relay.move x p) M G 0)
    (z : Span p r) (l : r≤N) :
    rangeAt G M.d N (clip x p.1)=r := by
  rw [rangeAt,aligned x z]
  exact measured h f pace origin l

theorem limited {a b : Tape} (e : ∀t≤N+length G d,a t=b t) :
    rangeAt G d N a=rangeAt G d N b := enough sweep e

theorem advance {q : Point} {s : Nat} (a : Span p r) (b : Span q s) :
    Span (Flow.Paths.join p q) (r+s) := by
  obtain ⟨n,u,v⟩ := a
  obtain ⟨m,h,k⟩ := b
  exact ⟨n+m,by unfold Flow.Paths.join;dsimp;omega,by unfold Flow.Paths.join;dsimp;omega⟩

end Chain.Escort.Wake.Lag

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
