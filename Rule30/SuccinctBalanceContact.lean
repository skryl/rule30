import Rule30.SuccinctBalanceShield

/-! A simultaneous first hit for the sum of two computed charges.
Only three fixed local patterns are needed for each record.
No comparison with a clock reading is made by the detector. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Quad
open Rearm (Machine West)
attribute [local irreducible] Rule30.run
variable {x : Row} {v : Plan} {n i j t u : Nat} {b : Bool} {w : List Bool}

theorem plateCopy {j t : Nat} (h : Agree (West x n) (Tile.word true).testBit 2075)
    (l : j<1551) :
    Tile.Mark.present (frame x t) (n+j) ↔
    Tile.Mark.present (frame (complete x n (Tile.word true).testBit) t) (n+j) := by
  unfold Tile.Mark.present
  exact forall_congr' fun i => forall_congr' fun e => by
    rw [Ruler.same (localCopy h) _ _ (by omega)]

theorem onlyMark {u : List Op} {d : Nat} (a : Machine x n 0 (supply u d))
    (l : t≤1019) (e : j≤4) (z₀ : Tile.Mark.present (frame x t) (n+(415+t+29*j))) :
    t=1019 ∧ j=2 := by
  have h := a.west
  rw [returnInstall] at h
  have b : Agree (West x n) (Tile.word true).testBit 2075 := by rw [h];exact face _
  obtain ⟨y,f,g⟩ := mock (supply u d) 0
  let v := Sensor.translate y (↑n-2)
  have w : West v n=supply u d := by
    rw [←f]
    funext i
    change y (-↑(n+i:Nat)+(↑n-2))=y (-↑(2+i:Nat))
    congr 1
    omega
  have d' : Quiet v n 0 := by
    intro i
    rw [←g i,Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
      Ruler.frame,Ruler.frame,Ruler.frame,Ruler.frame,Sensor.move,Sensor.move]
    congr 2 <;> omega
  let z := (Tile.word true).testBit
  have p : Partial x n 0 z 2075 := ⟨a.space,a.live,b⟩
  have c : Tile.Cell (complete x n z) n true := by
    rw [Tile.Cell,Strip,completed]
    exact fun _ _ => rfl
  have r : Tile.Race (complete x n z) (complete v n z) n 0 true := by
    refine ⟨a.space,by rw [completed,completed],c,p.finish.live,?_⟩
    have e : ∀i≥(1:Int)-↑n,complete v n z i=v i := fun i _ => if_neg (by omega)
    intro i
    rw [←d' i,Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
      Ruler.same e _ _ (by omega),Ruler.same e _ _ (by omega)]
  have m : Agree (West v n) z 2075 := by rw [w,returnInstall];exact face _
  rw [plateCopy b (by omega)] at z₀
  apply Tile.Triple.exclusive r l e _ z₀
  rw [←plateCopy m (by omega)]
  exact Safe.excludes (idleStock u d) a.space w d' _ _ (by omega)

theorem atGate (a : Machine x n 0 (third v i)) (l : t≤1019) (e : j≤4)
    (h : Tile.Mark.present (frame x t) (n+(415+t+29*j))) : t=1019 ∧ j=2 := by
  unfold third at a
  rw [Balance.copy a (by omega)] at h
  exact onlyMark (Balance.start a) l e h

theorem uniqueHit (h : Tile.first (row v w b) t) (j : Nat)
    {r : Nat} (a : r≤t+21618*j+10780+delay v (count w+j)) (l : u≤2)
    (z : sensor (run (row v w b) r) j (29*u)) :
    r=t+21618*j+10780+delay v (count w+j) ∧ 29*u=delay v (count w+j) := by
  have s : 1025≤t := by
    rw [((exactly _ _ _ _).mp h).2]
    unfold whenZero
    omega
  have c : moment v w t j≤r :=
    Nat.le_of_not_gt (fun q => silentUntil h j (by omega) q z)
  have k : ∃d≤2,delay v (count w+j)=29*d := by
    unfold delay
    refine ⟨_,?_,rfl⟩
    cases (v (count w+j)).1 <;> cases (v (count w+j)).2 <;> decide
  obtain ⟨d,p,g⟩ := k
  have y := live h j
  rw [position _ _ _ (by omega)] at z
  let f := r-moment v w t j
  have q : f≤1019 := by unfold f moment;unfold moment at c;omega
  have b' := atGate y q (j:=2+d-u) (by omega)
  rw [←Ruler.add,show moment v w t j+f=r by unfold f;omega,
    show triggerRay t j+(415+f+29*(2+d-u))=r+4355+7714*j-29*u by
      unfold triggerRay f moment;unfold moment at c;omega] at b'
  have m := b' z
  unfold f moment at m
  unfold moment at c
  omega

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
