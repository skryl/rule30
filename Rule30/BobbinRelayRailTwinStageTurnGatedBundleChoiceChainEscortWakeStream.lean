import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakePath

/-!
One constant-width physical trace separates bounded intervals of candidate labels.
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

variable {M : Machine} {x : Row} {G d i k m n L : Nat}

def sensor (x : Row) (G d i L t : Nat) :=
  sample x (lane (duration G d) (speed G d) L t+↑(15*i : Nat)) (15*i+t)

theorem passage (h : Room M G) (x : Row) (i L k t : Nat) :
    sensor x G M.d i L (duration G M.d*k+t)=
      viewAt (row x G M.d i k) (lane (duration G M.d) (speed G M.d) L) t := by
  have e := stride h
  have v := congrArg (·*k) e.2.2
  dsimp only at v
  rw [Nat.add_mul] at v
  rw [sensor,viewAt,physical,transport e.1]
  dsimp only [sample]
  rw [(frame G M.d i k).1,(frame G M.d i k).2,Nat.add_assoc (15*i) (duration G M.d*k) t]
  have r : lane (duration G M.d) (speed G M.d) L t-↑(speed G M.d*k)+↑(15*i : Nat)=
      lane (duration G M.d) (speed G M.d) L t+↑(15*i+duration G M.d*k:Nat)-↑(length G M.d*k) := by omega
  rw [r]

theorem collect (h : Room M G) (f : Active x M G i) (p : 0<m)
    (l : widthAt G M.d m≤L) (k : Nat) :
    ∃t≤L,sensor x G M.d i L (duration G M.d*k+t)≠
      sensor x G M.d i L (duration G M.d*(k+m)+t) := by
  have v := stride h
  have y := present h f (k+m)
  rw [shift] at y
  have u := witness (marked h (present h f k)) (cone h p).1 (cone h p).2
    (left h y (present h f k)) l (path v.1 v.2.1 L) (zero ..)
  obtain ⟨t,r,b⟩ := u
  refine ⟨t,r,?_⟩
  rw [passage h,passage h,shift]
  exact b

def chunk (x : Row) (G d i L k : Nat) : Fin (L+1) → Bool × Bool :=
  fun t => sensor x G d i L (duration G d*k+t)

theorem sharp (h : Room M G) (f : Active x M G i) (u : k<m) (v : m≤k+n)
    (l : widthAt G M.d n≤L) :
    chunk x G M.d i L k≠chunk x G M.d i L m := by
  obtain ⟨t,z,b⟩ := collect h f (show 0<m-k by omega)
    (Nat.le_trans (larger G M.d (by omega)) l) k
  rw [Nat.add_sub_of_le (Nat.le_of_lt u)] at b
  exact fun e => b (congrFun e ⟨t,by omega⟩)

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
