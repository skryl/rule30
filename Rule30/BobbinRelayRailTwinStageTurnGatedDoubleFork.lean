import Rule30.BobbinRelayRailTwinStageTurnGatedDoubleScale
import Rule30.GridRevisitClockRailCounterRestart
import Rule30.BobbinRelayRailTwinStageRaceLockRun

/-!
After the rear selects a subtraction, the resulting front value itself
selects whether a new count grows. The second test consumes the front.
The complete earlier rear is readable on the same orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

set_option maxRecDepth 1100
open Rule30.Grid.Revisit.ClockRail.Machine

namespace Fork

def sign : Code := ⟨true,false⟩
def layer := Repeat.unscan (train pulse [] 91) (Restart.pin Race.tail)
def supply (B : Nat) := Repeat.unscan (train pulse [] (19+B)) (block sign layer)
def time (B : Nat) := tick B+1365

variable {x : Tape} {n B i j k m r d : Nat} {a : Bool}

theorem launch (p : Loaded x n (B+i) j a (supply B)) :
    Pair (steps x (tick B)) (n+407) (lead (j != 0)) (marker (j != 0)) i (j+23+B) ∧
    drop (steps x (tick B)) (n+407)=block sign layer := by
  obtain ⟨h,t⟩ := p.crossing
  rw [show B+i+19=i+(19+B) by omega] at h
  obtain ⟨u,z⟩ := delay h
  rw [show tick B=28+15*(19+B) by unfold tick;omega,steps_add,
    show j+23+B=j+4+(19+B) by omega]
  refine ⟨u,?_⟩
  have e := z.future
  simp only [At,train_len,show pulse.length=15 by rfl,List.length_nil,Nat.add_zero] at e
  rw [Repeat.before,e,t,supply,Repeat.packed]

theorem rear (p : Loaded x n (B+i) j a (supply B))
    (l : r≤j) (u : n+407≤d) :
    readAt (config x n) (rearTime d r)=(r==j) := by
  have t := (later p.crossing.1).1.backward
  rw [←steps_add] at t
  have e := terminal (n:=n+406) (r:=r+23) t (by omega)
  rw [show 15*(r+23)+12=15*r+357 by omega] at e
  rw [sampleAt,rearTime,steps_add,←run_eq,observe _ _ _ _ (by omega) (by omega)]
  simpa using e

private theorem placed (p : Loaded x n (B+i) j a (supply B)) :
    Primed (steps x (tick B)) (n+407) pulse
      (15*(0+(Rear.value i j).i)) (lead (Rear.value i j).b) := by
  rw [Nat.zero_add]
  exact (launch p).1.forward

theorem debitHere (p : Loaded x n (B+i) j a (supply B)) :
    debitAt (config x n) B 0=false ↔ i=0 ∧ j≠0 := by
  have e := debit (by omega) (placed p) (launch p).2
  rw [←steps_add,←run_eq,Value.bad] at e
  rw [debitAt,translate]
  dsimp only [atTime,Cascade.frame,tick] at e
  rw [Int.zero_add,show 313+15*B+(15*0+1350)=1663+15*B+1365*0 by omega] at e
  rw [show 15*(B:Int)-294-593*↑(0:Nat)-↑(n+407 : Nat)=
    (↑(1663+15*B+1365*0 : Nat)-↑(n+407+1957 : Nat) : Int) by omega]
  simpa [sign,Rear.value] using e

theorem arithmetic (p : Loaded x n (B+i) j a (supply B)) (l : Rear.cost j≤i) :
    Primed (steps x (time B)) (n+2365) pulse (15*(i-Rear.cost j)) (lead true) ∧
    drop (steps x (time B)) (n+2365)=Restart.pin Race.tail := by
  have allowed : (Rear.value i j).enabled sign := by
    apply Classical.byContradiction
    intro v
    have e := (Value.bad _ _).mp v
    cases j <;> simp [Rear.value,Rear.cost] at e l <;> omega
  obtain ⟨h,t⟩ := renew (by omega) (placed p) (launch p).2 allowed
  have e : (Rear.value i j).next sign=⟨i-Rear.cost j,true⟩ := (Value.table _ _).2.2.1
  rw [e] at h
  change Primed _ _ pulse (15*(91+(i-Rear.cost j))) (lead true) at h
  rw [Nat.add_comm 91] at h
  have a := Race.consume (r:=91) (by decide) h
  have r := Renew.prefixTrain (r:=91) (AndWave.exactFront h) (by omega)
  rw [time,steps_add]
  refine ⟨a,?_⟩
  change drop (steps _ (15*91)) (n+407+1958)=_
  rw [Repeat.before,r,t,layer,Repeat.packed]

theorem contact (p : Loaded x n (B+i) j a (supply B)) (l : Rear.cost j≤i) :
    let y := config x n
    let b := Restart.bit (i-Rear.cost j)
    Rule30.run y (1679+15*B) (15*(B:Int)-279)=b ∧
    Rule30.run y (1679+15*B) (15*(B:Int)-280)=b := by
  obtain ⟨h,d⟩ := arithmetic p l
  obtain ⟨u,v⟩ := Restart.contact h d
  dsimp only
  rw [translate,translate]
  rw [←steps_add,←run_eq] at u v
  dsimp only [atTime,Cascade.frame,time,tick] at u v
  rw [show 313+15*B+1365+1=1679+15*B by omega,Int.zero_add] at u v
  rw [show 15*(B:Int)-279-↑(n+407 : Nat)=↑(1679+15*B : Nat)-↑(n+2365 : Nat) by omega,
    show 15*(B:Int)-280-↑(n+407 : Nat)=↑(1679+15*B : Nat)-↑(n+2365+1 : Nat) by omega]
  exact ⟨u,v⟩

theorem release (p : Loaded x n (B+i) j a (supply B)) (l : Rear.cost j≤i) :
    Primed (steps x (time B)) (n+2376) pulse 0 (lead (Restart.bit (i-Rear.cost j))) ∧
    drop (steps x (time B)) (n+2376)=Race.tail :=
  Restart.release (by omega) (arithmetic p l).1 (arithmetic p l).2

end Fork

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
