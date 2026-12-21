import Rule30.LampStopCarrier29RimQuarterDuetBridgeHome

/-! A single pair of absolute exterior phases works for all input
capacities, controllers and paired banks. Fewer than 35 passive command
pairs suffice to align the eastern phase. This adjustment needs no input
bits, assigned tally or computed command outputs. -/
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
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Launch
open Grid.Revisit.PhaseCounter
open Borrow
open HiddenTile.Register (detector)

def western (i : Int) := decide (i%2=0)
def extend (a : Bank) (j : Nat) := a++List.replicate j (false,false)
def first (K M : Nat) (c : Controller) (a : Bank) :=
  ((3*(offset K M c a-↑(715*(16*K):Nat)))%5).toNat
def second (K M : Nat) (c : Controller) (a : Bank) :=
  ((offset K M c (extend a (first K M c a))-↑(715*(16*K):Nat))%7).toNat
def spare (K M : Nat) (c : Controller) (a : Bank) := first K M c a+5*second K M c a
def pad (K M : Nat) (c : Controller) (a : Bank) :=
  extend (extend a (first K M c a)) (5*second K M c a)

theorem periods (i : Int) : western (i-2)=western i ∧ Wall.eastern 0 (i+35)=Wall.eastern 0 i :=
  ⟨by rw [western,western,show (i-2)%2=i%2 by omega],Wall.rightPeriod _ _⟩

theorem short (K M : Nat) (c : Controller) (a : Bank) : spare K M c a<35 := by
  unfold spare second first
  omega

theorem padded (K M : Nat) (c : Controller) (a : Bank) :
    (pad K M c a).length=a.length+spare K M c a := by
  simp [pad,spare,extend,Nat.add_assoc]

theorem same (K M : Nat) (c : Controller) (a : Bank) (b : Bool) :
    Return.tally b (pad K M c a)=Return.tally b a := by
  simp [Return.tally,Pair.Twist.Sense.result,pad,extend,List.count_append,List.count_replicate,
    Pair.Twist.Sense.choose]

theorem finalPlus (K M : Nat) (c : Controller) (a : Bank) (j : Nat) :
    final K M c (extend a j)=final K M c a+22712*j := by
  unfold final after Controller.delay extend
  rw [List.length_append,List.length_replicate]
  omega

theorem portPlus (c : Controller) (a : Bank) (j : Nat) :
    port c (extend a j)=port c a+31344*j := by
  unfold port Controller.width extend
  rw [List.length_append,List.length_replicate]
  omega

theorem shift (K M : Nat) (c : Controller) (a : Bank) (j : Nat) :
    (offset K M c (extend a j)-↑(715*(16*K):Nat))%5=
      (offset K M c a-↑(715*(16*K):Nat)-8632*↑j)%5 := by
  unfold offset Sensor.position Dock.port HiddenTile.Turn.origin HiddenTile.Turn.port
    HiddenTile.Buffer.center Dock.size
  rw [finalPlus,portPlus]
  omega

private theorem mod5 (d : Int) :
    (d-8632*↑((3*d)%5).toNat)%5=0 := by
  rw [show (d-8632*↑((3*d)%5).toNat)%5=(d-2*↑((3*d)%5).toNat)%5 by
    rw [Int.sub_emod,Int.mul_emod]
    conv => rhs;rw [Int.sub_emod,Int.mul_emod]
    rfl]
  omega

theorem five (K M : Nat) (c : Controller) (a : Bank) :
    (offset K M c (extend a (first K M c a))-↑(715*(16*K):Nat))%5=0 := by
  rw [shift]
  exact mod5 _

theorem aligned (K M : Nat) (c : Controller) (a : Bank) (j : Nat) :
    offset K M c (extend a (5*j))=offset K M c a-1292320*↑j := by
  unfold offset Sensor.position Dock.port HiddenTile.Turn.origin HiddenTile.Turn.port
    HiddenTile.Buffer.center Dock.size
  rw [finalPlus,portPlus]
  omega

private theorem mod35 (i u v : Int) (z : (u-v)%5=0) :
    (i+(u-1292320*↑((u-v)%7).toNat)-v+1)%35=(i-0+1)%35 := by
  have reduce (j : Nat) : (i+(u-1292320*↑j)-v+1)%35=(i+(u-15*↑j)-v+1)%35 := by
    rw [Int.add_emod,Int.sub_emod,Int.add_emod i,Int.sub_emod u,Int.mul_emod]
    conv => rhs;rw [Int.add_emod,Int.sub_emod,Int.add_emod i,Int.sub_emod u,Int.mul_emod]
    rfl
  rw [reduce]
  omega

theorem onePhase (K M : Nat) (c : Controller) (a : Bank) (i : Int) :
    Wall.eastern (16*K) (i+offset K M c (pad K M c a))=Wall.eastern 0 i := by
  have := five K M c a
  rw [Wall.eastern,Wall.eastern,pad,aligned,
    show (i+(offset K M c (extend a (first K M c a))-1292320*↑(second K M c a))-
      ↑(715*(16*K):Nat)+1)%35=(i-↑(715*0:Nat)+1)%35 from mod35 i _ _ this]

variable {K M : Nat} {w : List Bool}

theorem backgrounds (c : Controller) (a : Bank) (h : fits K M w) :
    let q := pad K M c a
    let x := board K M c q w
    let T := final K M c q
    (∀i<Landing.limit T T,x i=western i) ∧
    (∀i,19+↑(715*(16*K+406*M):Nat)≤i+offset K M c q → x i=Wall.eastern 0 i) := by
  refine ⟨(reached c _ h).past,fun i l => ?_⟩
  rw [board,Sensor.translate,raw,Wall.rightFrom _ _ (size h) _ (by rw [size h];omega)]
  exact onePhase _ _ _ _ _

theorem uniform (K M : Nat) (c : Controller) (a : Bank) :
    ∃q : Bank,q.length<a.length+35 ∧ (∀b,Return.tally b q=Return.tally b a) ∧
      ∀w : List Bool,fits K M w →
        (∀i<Landing.limit (final K M c q) (final K M c q),board K M c q w i=western i) ∧
        (∀i,19+↑(715*(16*K+406*M):Nat)≤i+offset K M c q →
          board K M c q w i=Wall.eastern 0 i) ∧
        ∀t,detector.fires (run (board K M c q w) t) ↔
          t=alarmDate K M c q ∧ Return.tally (c.run (live w)) a=0 := by
  refine ⟨pad K M c a,?_,same _ _ _ _,fun w h => ?_⟩
  · rw [padded]
    have := short K M c a
    omega
  have e := backgrounds c a h
  refine ⟨e.1,e.2,fun t => ?_⟩
  rw [alarm c _ h,same]

end Adjust.Quarter.Duet.Bridge.Launch
end Rule30.LampStop.Carrier29.Rim
