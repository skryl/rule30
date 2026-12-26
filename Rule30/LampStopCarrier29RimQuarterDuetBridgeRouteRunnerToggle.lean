import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerInfinite

/-! Two positive counts keep switching forever.
The test is always a comparison with two. A zero versus positive
test would see the same answer at every step on both inputs. -/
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
set_option maxRecDepth 1800
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner

namespace Feedback

def toggle : Block :=
  ⟨.twice,[.write true,.charge,.write false,.write true,.charge]⟩

def oscillate (b : Bool) := loop 2 [toggle] [true,b]
def phaseBit (b : Bool) (r : Nat) := b ^^ decide (r%2=1)

theorem switch (k : Nat) :
    toggle.result k=if 1<k then 1 else 2 := by
  have e (b : Bool) :
      cost [.write true,.charge,.write false,.write true,.charge] b=
        if b then 1 else 2 := by cases b <;> rfl
  rw [toggle,Block.result]
  dsimp only
  rw [e,Test.take]
  simp

theorem alternates (b : Bool) (r : Nat) :
    iterate [toggle] ([true,b].count true) r=1+(phaseBit b r).toNat := by
  induction r with
  | zero => cases b <;> rfl
  | succ r ih =>
    rw [iterate,result,result,switch,ih]
    have h : phaseBit b (r+1)=(!phaseBit b r) := by
      unfold phaseBit
      by_cases y : r%2=1
      · simp [y,show (r+1)%2≠1 by omega]
      simp [y,show (r+1)%2=1 by omega]
    rw [h]
    cases phaseBit b r <;> decide

theorem polarity (b : Bool) (r : Nat) :
    run (oscillate b) (8458+10175*r) (-1986-3917*↑r)=phaseBit b r := by
  have h := testAt 2 [true,b] (j:=0) rfl [] [] .twice
    [.write true,.charge,.write false,.write true,.charge] r
  change run (oscillate b) (Wall.boot 2+duration [toggle]*r+
      (duration []+(Rearm.ticks Test.twice.lead+moment Test.twice.mode 0)))
    (-↑(2+size [toggle]*r+size []+Rearm.span Test.twice.lead+9727:Nat)+
      ↑(Wall.boot 2+duration [toggle]*r+
      (duration []+(Rearm.ticks Test.twice.lead+moment Test.twice.mode 0)):Nat))=
    Test.twice.take (iterate [toggle] (3416*0+[true,b].count true) r) at h
  rw [Nat.mul_zero,Nat.zero_add,alternates,
    show duration [toggle]=10175 by decide,show size [toggle]=14092 by decide,
    show Wall.boot 2=982 by decide,
    show duration []+(Rearm.ticks Test.twice.lead+moment Test.twice.mode 0)=7476 by decide,
    show size []=0 by rfl,show Rearm.span Test.twice.lead=715 by decide,
    show 982+10175*r+7476=8458+10175*r by omega,
    show -↑(2+14092*r+0+715+9727:Nat)+(↑(8458+10175*r:Nat):Int)= -1986-3917*↑r by omega,
    show ∀a : Bool, Test.twice.take (1+a.toNat)=a by decide] at h
  exact h

theorem common :
    ∃l : Int,∃r : Nat,0<r ∧ ∀b,
      (∀i≤l,oscillate b i=oscillate false i ∧ oscillate b (i-r)=oscillate b i) ∧
      ∀i : Int,1449≤i → oscillate b i=Wall.eastern 2 i := by
  obtain ⟨l,r,h,u⟩ := exterior 2 (p:=[toggle]) (by simp)
  refine ⟨l,r,h,fun b => ⟨?_,(u [true,b] 0 rfl).2⟩⟩
  intro i d
  exact ⟨((u [true,b] 0 rfl).1 _ d).1.trans ((u [true,false] 0 rfl).1 _ d).1.symm,
    ((u [true,b] 0 rfl).1 _ d).2⟩

end Feedback

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
