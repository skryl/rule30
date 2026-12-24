import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagRead

/-! A single pair follows a periodic course slower than the front. An epoch adds exactly the speed deficit to the gap. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Chain.Escort.Wake.Lag
open Two.Residue (Machine)
open Balanced (Room Active)

variable {M : Machine} {x : Row} {G d i k s N : Nat}

/-- The origin is taken at the first zero-front epoch. -/
def stream (x : Row) (G d i s t : Nat) :=
  sample x (lane (duration G d) s 0 t+↑(15*i : Nat)) (15*i+t)

def block (x : Row) (G d i s k : Nat) : Tape := fun t =>
  stream x G d i s (duration G d*k+t)

theorem relative (h : Room M G) (x : Row) (i k : Nat) (v : s≤speed G M.d) :
    block x G M.d i s k =
      viewAt (row x G M.d i k) (fun t =>
        lane (duration G M.d) s 0 t + ↑((speed G M.d-s)*k:Nat)) := by
  funext t
  have e := stride h
  have u := congrArg (·*k) e.2.2
  dsimp only at u
  rw [Nat.add_mul] at u
  have g := Nat.mul_le_mul_right k v
  rw [block,stream,viewAt,physical,transport e.1]
  dsimp only [sample]
  rw [(frame G M.d i k).1,(frame G M.d i k).2,Nat.add_assoc (15*i) (duration G M.d*k) t]
  have r : lane (duration G M.d) s 0 t-↑(s*k)+↑(15*i : Nat)=
      lane (duration G M.d) s 0 t + ↑((speed G M.d-s)*k:Nat) +
        ↑(15*i+duration G M.d*k:Nat)-↑(length G M.d*k) := by
    rw [Nat.sub_mul];omega
  rw [r]

def readAt (G d s N : Nat) (f : Tape) :=
  gap (lane (duration G d) s 0) f (length G d) N

theorem recover (h : Room M G) (f : Active x M G i)
    (v : s≤speed G M.d) (l : (speed G M.d-s)*k≤N) :
    readAt G M.d s N (block x G M.d i s k)=(speed G M.d-s)*k := by
  have e := stride h
  rw [readAt,relative h x i k v]
  exact measured h (present h f k) (path e.1 (Nat.le_trans v e.2.1) 0)
    (by simp [lane]) l

def course (G d : Nat) := speed G d-1

theorem tally (h : Room M G) (f : Active x M G i) (l : k≤N) :
    readAt G M.d (course G M.d) N (block x G M.d i (course G M.d) k)=k := by
  have p := (drift h).1
  have v : course G M.d≤speed G M.d := Nat.sub_le _ _
  have u : (speed G M.d-course G M.d)*k=k := by
    rw [show speed G M.d-course G M.d=1 by unfold course; omega, Nat.one_mul]
  rw [recover h f v (u.symm ▸ l : (speed G M.d-course G M.d)*k≤N),u]

end Chain.Escort.Wake.Lag

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
