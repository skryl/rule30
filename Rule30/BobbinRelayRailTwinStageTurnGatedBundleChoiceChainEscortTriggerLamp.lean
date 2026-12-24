import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortTriggerFront

/-!
The instantaneous activation bank has an equally simple stationary timeline. The zero address is the actual meeting cell at the launch tick.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Trigger
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Launch (guide flight)
open Spine (Growing)

variable {u : Flow.Program} {G i j : Nat} {x : Row}

def home (x : Row) := Flow.Relay.move x (0,23614)
def read (x : Row) (j : Nat) := x (408-↑(21796*j : Nat))

theorem moves (x : Row) (p : Point) :
    Flow.Relay.move (home x) p=home (Flow.Relay.move x p) := by
  rw [home,home,Flow.Relay.joined,Flow.Relay.joined]
  rw [show Flow.Paths.join (0,23614) p=Flow.Paths.join p (0,23614) by simp [Flow.Paths.join,Nat.add_comm]]

theorem literal (f : Active x G u i) (k : Nat) :
    x (407-↑k)=Flow.film (bank G u) 0 k := by
  obtain ⟨a,n,B,_,rfl⟩ := f
  rw [Flow.row,Double.config,RingScan.row,if_neg (by omega),Flow.ready,Flow.page,Rec.concat,
    if_neg (by omega)]
  apply congrArg (Flow.film (bank G u) 0)
  omega

theorem lamp (h : Fits G u) (f : Active x G u i) (l : j+2≤G) :
    read (home x) j=(j==u 0) := by
  rw [read,home,Flow.Relay.move,Flow.view,Rule30.run,Int.natCast_zero,Int.add_zero,
    show (408:Int)-↑(21796*j : Nat)-↑(23614:Nat)=407-↑(station j) by unfold station;omega,
    literal f,pin h l]

theorem later (h : Fits G u) (f : Active x G u i) (k : Nat) (l : k≤i) :
    Active (Flow.Relay.move x (15*k,0)) G u (i-k) := by
  have a := fresh (r:=0) (t:=k) (n:=i-k) h f (by simp) (by simp [Nat.add_sub_of_le l])
  simpa [Tandem.point,Flow.after] using a

theorem fixedPin (h : Fits G u) (f : Active x G u i) (l : 15*j+2≤G) (s : 21796*j≤i) :
    Rule30.run (home x) (326940*j) 408=(15*j==u 0) := by
  have a := lamp h (later h f _ s) l
  rw [←moves,read,Flow.Relay.move,Flow.view] at a
  dsimp only at a
  rw [Int.natCast_zero,Int.sub_zero,
    show 15*(21796*j)=326940*j by omega,show 21796*(15*j)=326940*j by omega,
    Int.sub_add_cancel] at a
  exact a

end Escort.Trigger

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
