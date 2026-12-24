import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortBeaconReturn

/-!
Read the lane afresh from at most five raw cells after the return, even if the probe remembers no command.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Beacon
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

open Two.Ray (Table)
variable {M : Machine} {m i j q k h : Nat} {u : Table m} {x : Row}

def receiver (d k : Nat) := Flash.wall (Dwell.span d*(6*k)) 0
def test (x : Row) (d : Nat) (p : Point) (k : Nat) :=
  high x (Flow.Paths.join p (receiver d k))

def heard (x : Row) (d : Nat) (p : Point) (h : Nat) :=
  Dwell.lane h ∧ (∀ k,0<k → k<h%7-1 → test x d p k=true) ∧ test x d p (h%7-1)=false

theorem between (l : Dwell.lane h) : 2≤h%7 ∧ h%7≤6 := by unfold Dwell.lane at l;omega

theorem named {b : Nat} (l : Dwell.lane h) (v : Dwell.lane b) (t : h%7-1=b%7-1) : h=b := by
  unfold Dwell.lane at l v;omega

theorem unique (x : Row) (d : Nat) (p : Point) {b : Nat} (a : heard x d p h) (v : heard x d p b) :
    h=b := by
  have y := between a.1
  have z := between v.1
  rcases Nat.lt_trichotomy (h%7-1) (b%7-1) with e|e|e
  · have w := v.2.1 _ (by omega) e
    rw [a.2.2] at w;contradiction
  · exact named a.1 v.1 e
  have w := a.2.1 _ (by omega) e
  rw [v.2.2] at w;contradiction

theorem bit (f : Dwell.ready x M i) (q k : Nat) :
    test x M.d (Spine.beam 3 (Dwell.span M.d*q)) k=(1==Dwell.tape M (Dwell.span M.d*(q+6*k))) := by
  rw [test,high,receiver,Spine.beam,Flash.wall,Balanced.sum,show scale 3-1=13 by decide,
    Dwell.lamp f _ (by omega),Nat.mul_add]

theorem sound (f : Dwell.ready x (machine u) i) (e : q%7=h%7) (v : Dwell.lane h) :
    heard x (machine u).d (Spine.beam 3 (Dwell.span (machine u).d*q)) h := by
  have y := between v
  refine ⟨v,?_,?_⟩
  · intro k a b
    rw [bit f,glow u (by omega),decide_eq_true (by omega)]
  rw [bit f,glow u (by omega),decide_eq_false (by omega)]

theorem recoverKey (f : Dwell.ready x (machine u) i)
    (v : Valid m j) (b : i≤j) (l : ¬(machine u).done j) :
    heard x (machine u).d (Dwell.origin (machine u).d i j (Dwell.delay (machine u) j)) h ↔
    h=Dwell.key (machine u) j := by
  obtain ⟨q,e,t⟩ := position v b l
  have y := sound f t ((supports u).2.2 _ l).1
  rw [Dwell.origin,←show anchor (machine u) i j=Dwell.initialFrame _ _ _ _ from rfl,e]
  exact ⟨fun z => unique _ _ _ z y, by rintro rfl;exact y⟩

end Escort.Beacon

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
