import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismCourse

/-!
A genuine live contact leads to a later genuine contact, preserving the full machine invariant.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Prism
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Beacon (Valid)
open Two.Ray (Table)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

variable {x : Row} {m i j : Nat} {u : Table m} {s : State}

def Active (M : Machine) (i j : Nat) (s : State) :=
  ∃h,Here (bias M.d i) (.gate h) (Dwell.hit M.d i j) s

theorem setup (a : 0<i) (f : Dwell.ready x (Beacon.machine u) i) :
    ∃s,Route (turn x (bias (Beacon.machine u).d i)) (Beacon.machine u).d startState s ∧ Active (Beacon.machine u) i (21*i) s := by
  have z := Beacon.large u
  have y := beginning z f
  rcases y with ⟨_,e⟩|e
  · have g := congrArg Prod.snd e
    rw [entry,Flash.wall,Beacon.stamp,Dwell.hit,Flash.wall,Beacon.stamp] at g
    dsimp only [Flow.Paths.join,pivot] at g
    have t := (range (Beacon.machine u).pos a (show 21*i≤21*i by omega)).1
    omega
  obtain ⟨v,h,b⟩ := e _ (atStart ..)
  exact ⟨v,h,0,b⟩

theorem halt (f : Dwell.ready x (Beacon.machine u) i) (w : Active (Beacon.machine u) i j s)
    (l : (Beacon.machine u).done j) :
    step (turn x (bias (Beacon.machine u).d i)) (Beacon.machine u).d s=none := by
  obtain ⟨h,g⟩ := w
  have e := (guards x g).trans (stopped f l)
  obtain ⟨r,t,_,_,rfl⟩ := g
  rw [step,e,decision]
  rfl

theorem cycle (p : 12343 ∣ (Beacon.machine u).d) (a : 0<i) (b : 21*i≤j)
    (f : Dwell.ready x (Beacon.machine u) i) (v : Beacon.Valid m j) (w : Active (Beacon.machine u) i j s)
    (l : ¬(Beacon.machine u).done j) :
    let n := (Beacon.machine u).next j
    Beacon.Valid m n ∧ 21*i≤n ∧
      ∃s',Route (turn x (bias (Beacon.machine u).d i)) (Beacon.machine u).d s s' ∧
        Active (Beacon.machine u) i n s' := by
  obtain ⟨h,g⟩ := w
  have z := Beacon.large u
  have t := Beacon.supports u
  have y : i≤j := by omega
  have k := (Beacon.recoverKey f v y l).mpr rfl
  have q := ((acquired z p a b t f l h).follow (read z k)).path (course z t f y l)
  obtain ⟨s',r,b'⟩ := q _ g
  exact ⟨Beacon.update v l,Nat.le_trans b (Nat.le_of_lt (Flash.grows t.1 l)),s',r,_,b'⟩

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
