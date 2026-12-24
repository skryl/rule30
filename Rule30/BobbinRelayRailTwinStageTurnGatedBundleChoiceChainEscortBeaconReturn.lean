import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortBeaconWindow

/-!
The first enabled raw high, with no exact line comparison, determines the proper arrival.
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
variable {M : Machine} {m i j q k : Nat} {u : Table m} {x : Row} {p : Point}
variable {E : Point → Bool}

def stage (M : Machine) (i j k : Nat) :=
  Dwell.place M.d i j (Dwell.delay M j) k

theorem sensor (f : Dwell.ready x M i) (j k : Nat) :
    high x (stage M i j k)=(1==Dwell.tape M (Dwell.frames M.d i j (Dwell.delay M j) k)) := by
  have := Dwell.balance M.d i j (Dwell.delay M j) k
  rw [stage,high,Dwell.place,Dwell.lamp f _ (by omega)]

theorem earlier (s : Supported M) (a : Allows M.d E) (f : Dwell.ready x M i)
    (l : i≤j) (y : anchor M i j=Dwell.span M.d*q)
    (t : k<Dwell.distance M.d j (Dwell.delay M j)) : fire x E (stage M i j k)=false := by
  have h := Dwell.relative M.pos l (Dwell.delay M j) k
  rw [fire]
  by_cases b : 13*Dwell.frames M.d i j (Dwell.delay M j) k+900*M.d<Dwell.cost M.d i j (Dwell.delay M j) k
  · rw [stage,Dwell.place,a.2 _ _ b,Bool.false_and]
  rw [sensor f,quiet (q:=q) s (by rw [←y];unfold anchor Dwell.initialFrame Dwell.frames;omega)
    (by rw [←y];unfold anchor Dwell.initialFrame Dwell.frames at *;omega)]
  simp

theorem arrived (a : Allows (machine u).d E) (f : Dwell.ready x (machine u) i)
    (v : Valid m j) (l : i≤j) (b : ¬(machine u).done j) :
    fire x E (stage (machine u) i j (Dwell.distance (machine u).d j (Dwell.delay (machine u) j)))=true := by
  obtain ⟨q,y,t⟩ := position v l b
  have h := (Dwell.supported (table u)).2.2 j b
  change Dwell.lane (Dwell.key (machine u) j) ∧ _ at h
  have c := h.1
  unfold Dwell.lane at c
  have e : q%7≠0 := by omega
  have g : q%7≠1 := by omega
  rw [fire,sensor f,stage,Dwell.arrival (machine u).pos l,Dwell.origin,Spine.beam,show scale 3-1=13 by decide,
    a.1,Bool.true_and]
  change (1==Dwell.tape (machine u) (anchor (machine u) i j))=true
  rw [y,glow u e,decide_eq_true g]

theorem proper (a : Allows (machine u).d E) (f : Dwell.ready x (machine u) i)
    (v : Valid m j) (g : 0<j) (l : i≤j) (b : ¬(machine u).done j) :
    returnTo x E (Dwell.atSlot (machine u).d i j (Dwell.delay (machine u) j)) p ↔
      p=Dwell.origin (machine u).d i j (Dwell.delay (machine u) j) := by
  obtain ⟨q,y,_⟩ := position v l b
  have h := (Dwell.long (machine u).pos g (Dwell.delay (machine u) j)).1
  have w := walk (x:=x) (q:=p) E (fun k => stage (machine u) i j (21+k))
    (Dwell.distance (machine u).d j (Dwell.delay (machine u) j)-21)
    (fun k => Dwell.more ..)
    (fun _ r => earlier (supports u) a f l y (by omega))
    (by dsimp only;rw [Nat.add_sub_of_le h]; exact arrived a f v l b)
  dsimp only at w
  simp only [Nat.add_sub_of_le h,Nat.add_zero,stage,Dwell.arrival (machine u).pos l] at w
  rw [returnTo,Dwell.exits]
  exact w

end Escort.Beacon

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
