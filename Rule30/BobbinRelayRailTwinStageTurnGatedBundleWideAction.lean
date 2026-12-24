import Rule30.BobbinRelayRailTwinStageTurnGatedBundleWideSource
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleWidePlate
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleShared

/-!
At the modified count the zero test is copied and fed to XOR.
A later cut has both counts and the programmed marker.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Reread

def wire (c : Bool) (s : Tape) :=
  Rec.concat Race.plus 713 (Rec.concat (Race.Guard.bits c).testBit 195 s)
def finish (B : Nat) := 958+15*B

variable {x s : Tape} {n B i j : Nat} {a b c : Bool} {f : Program}

namespace Ready

private theorem window (p : Ready x n (B+i) j a (wire c s)) (l : Rear.cost j≤i) :
    Window (steps x (time B)) (n+1120) 195 (Race.Guard.bits c).testBit := by
  have e := (p.toInput.pending l).2.future
  simp only [At,train_len,show pulse.length=15 by rfl,List.length_nil,Nat.add_zero] at e
  have h := (Stage.unpack p.toInput.transfer.2).1
  intro k hk
  change drop (steps x (time B)) (n+1120) k=_
  rw [show time B=28+15*(53+B) by unfold time;omega,steps_add,Repeat.before,e,
    fillLocalMany (x:=drop (steps x 28) (n+1120)) (y:=(Race.Guard.bits c).testBit) h _ k hk]
  exact (Race.Guard.Stable.guard c).still _ _ hk

theorem contacts (p : Ready x n (B+i) j a (wire c s)) (l : Rear.cost j≤i) :
    let y := steps x (time B)
    let z := (i-Rear.cost j==0)
    steps y 1 (n+1120)=z ∧ steps y 2 (n+1121)=z ∧ steps y 2 (n+1122)=z ∧
    steps y 2 (n+1123)=c ∧ steps y 3 (n+1123)=(z ^^ c) := by
  have h := (p.toInput.pending l).1.forward
  let y := steps x (time B)
  let d := drop y (n+1120)
  have e : d=Race.Guard.load c (fillTrace (train pulse [] 9) (drop d 195)) := by
    rw [Race.Guard.load,Race.Guard.pad,Repeat.unpacked]
    funext r
    by_cases z : r<195
    · exact (p.window l r z).trans (if_pos z).symm
    rw [Rec.concat,if_neg z,drop,show 195+(r-195)=r by omega]
  exact Race.Guard.actual (by omega) h e

theorem signal (p : Ready x n (B+i) j a (wire c s)) (l : Rear.cost j≤i) :
    let y := Double.config x n
    let z := (i-Rear.cost j==0)
    Rule30.run y (824+15*B) (111+15*(B:Int))=z ∧
    Rule30.run y (826+15*B) (110+15*(B:Int))=(z ^^ c) := by
  obtain ⟨u,_,_,_,v⟩ := p.contacts l
  rw [←steps_add,←run_eq] at u v
  dsimp only [atTime,Cascade.frame,time] at u v
  rw [Int.zero_add] at u v
  rw [show 823+15*B+1=824+15*B by omega] at u
  rw [show 823+15*B+3=826+15*B by omega] at v
  dsimp only
  rw [Double.translate,Double.translate,
    show 111+15*(B:Int)-↑(n+407 : Nat)=↑(824+15*B : Nat)-↑(n+1120 : Nat) by omega,
    show 110+15*(B:Int)-↑(n+407 : Nat)=↑(826+15*B : Nat)-↑(n+1123 : Nat) by omega]
  exact ⟨u,v⟩

theorem across (p : Ready x n (B+i) j a (wire c s)) :
    Pair (steps x 28) (n+1315) (lead c) (residual (j != 0) c)
      (52+B+credit i j+9) (j+reserve (j != 0)+3) ∧
    drop (steps x 28) (n+1315)=s := by
  obtain ⟨g,u⟩ := p.toInput.transfer
  obtain ⟨w,t⟩ := Stage.unpack u
  have v := (Stage.unpack p.toInput.toLoaded.crossing.2).1
  have y := (Double.ready (Double.runs p.ends.back p.fixed) p.supply).1
  have z := intactAcross p.spare (joinPlate p.fixed y v)
  exact ⟨⟨Race.Guard.advance (by omega) g.forward w,protect z w⟩,t⟩

theorem returned (p : Ready x n (B+i) j a (wire c s)) (l : Rear.cost j≤i) :
    Pair (steps x (finish B)) (n+1315) (lead c) (residual (j != 0) c)
      (i-Rear.cost j) (j+reserve (j != 0)+3+(62+B)) ∧
    Double.Scheduled (steps x 28) (n+1315) (62+B) := by
  have h := p.across.1
  rw [show 52+B+credit i j+9=i-Rear.cost j+(62+B) by
    cases j <;> simp [credit,Rear.cost] at l ⊢ <;> omega] at h
  rw [show finish B=28+15*(62+B) by unfold finish;omega,steps_add]
  exact delay (by omega) (by omega) h

theorem placed (p : Ready x n (B+i) j a (wire c (stock f 0))) (l : Rear.cost j≤i) :
    Placed (steps x (finish B)) (n+1315) ⟨i-Rear.cost j,c⟩ f := by
  obtain ⟨u,t⟩ := p.returned l
  refine ⟨by omega,u.forward,?_⟩
  rw [show finish B=28+15*(62+B) by unfold finish;omega,steps_add]
  exact t.restore p.across.2

end Ready

end Reread

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
