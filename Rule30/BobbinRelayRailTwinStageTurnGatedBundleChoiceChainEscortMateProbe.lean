import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateRestore

/-!
Two independent sixteen-mode pulse generators. Neither receives the other's observations.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Mate
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Two.Ray (Table)
open Dwell (Supported)

def value (i : Fin 5) : Nat :=
  if i.val=0 then 2 else if i.val=1 then 3 else
  if i.val=2 then 6 else if i.val=3 then 12 else 18

theorem present (i : Fin 5) : Dwell.lane (value i) := by
  unfold value Dwell.lane
  repeat' split
  all_goals omega

theorem increasing {i k : Fin 5} (l : i.val<k.val) : value i<value k := by
  have := k.isLt
  unfold value
  repeat' split
  all_goals omega

theorem existsSlot {h : Nat} (e : Dwell.lane h) : ∃i,value i=h := by
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  exact ⟨4,rfl⟩

inductive Mode
  | scan
  | read (i : Fin 5)
  | wait (i : Fin 5)
  | send (i : Fin 5)
deriving DecidableEq

structure State where
  mode : Mode
  pos : Point

def first : State := ⟨.scan,GuardRun.gate⟩
def leave : Point := (31665,1003)
def beginRead : Point := (370290*2-31665,543348*2+45410-46413)

def sense (x : Row) (s : State) : Bool :=
  match s.mode with
  | .scan => !(GuardRun.guard x s.pos == (true,true))
  | .send _ => false
  | _ => tap x s.pos

def table (d : Nat) (s : Bool) (b : Bool) : Mode → Mode × Point
  | .scan => if b then (.read 0,beginRead) else (.scan,out d s)
  | .read i =>
    if b then (.wait i,runIn d s (value i))
    else if a : i.val<4 then
      let k : Fin 5 := ⟨i.val+1,by omega⟩
      (.read k,Flash.wall (value k-value i) 0)
    else (.read i,Flash.wall 1 0)
  | .wait i =>
    if b then (.send i,exitTo d s (value i))
    else (.wait i,again d s (value i))
  | .send i => (.send i,retreat d s (value i))

def step (x : Row) (d : Nat) (s : Bool) (a : State) : State :=
  let d₁ := table d s (sense x a) a.mode
  ⟨d₁.1,Flow.Paths.join a.pos d₁.2⟩

inductive Emit (x : Row) (d : Nat) (s : Bool) : State → Point → Prop
  | now {i p} : Emit x d s ⟨.send i,p⟩ p
  | next {a p} : Emit x d s (step x d s a) p → Emit x d s a p

def signal (x : Row) (d : Nat) (s : Bool) (p : Point) := Emit x d s first p

def togetherAt (x : Row) (d : Nat) (q : Point) :=
  signal x d false (Flow.Paths.join q Dwell.pin) ∧ signal x d true (Flow.Paths.join q Dwell.pin)

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
