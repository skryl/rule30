import Rule30.BobbinRelayRailTwinStageRaceOpposedBridgeFront
import Rule30.BobbinRelayRailTwinStageRaceOpposedBridgePositive
import Rule30.BobbinRelayRailTwinStageRaceOpposedBridgeCleared
import Rule30.BobbinRelayRailTwinStageRaceOpposedBridgeIdle

/-!
The 174-ray conditional update and 268-ray countdown now occur
in a single orbit. On a positive rear the endpoint remains exact
to the last round. On a cleared input the idle branch guarantees
a continuing contact for an additional thirteen rounds.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Bridge
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


structure Live (x : Tape) (n i j : Nat) (b : Bool) : Prop where
  rear : At x n (train pulse (endpoint b) j)
  ahead : Ahead x n i
  marker : Future (steps x (15*i)) n (Turn.lead false)

variable {x : Tape} {n i j r : Nat} {a b : Bool}

theorem bridge (hn : 2≤n)
    (h : Pair x n (Turn.lead false) (Keep.marker b) i j) (d : drop x n=tail) :
    Live x (n+534) (i+24) (j+3) b ∧ drop x (n+534)=Drain.base := by
  obtain ⟨w,t⟩ := Stage.unpack d
  have v := advance hn h.forward w
  refine ⟨⟨?_,AndWave.exactFront v,v.mark⟩,t⟩
  cases b
  · exact passPositive h.backward w
  exact passCleared h.backward w

theorem initial (hn : 2≤n) (p : 0<i)
    (h : Joint (steps x 2) n i j a) (d : drop x n=Keep.stock tail) :
    Live (steps x 122) (n+708) (Keep.result i j+24) (j+13) (j==0) ∧
    drop (steps x 122) (n+708)=Drain.base := by
  obtain ⟨u,t⟩ := Keep.both hn p h d
  exact bridge (by omega) u t

theorem normal (hn : 2≤n) (h : Live x n i (j+1) b) (d : drop x n=Drain.base) :
    Pair x (n+268) (Turn.lead false) (endpoint b) (i+12) (j+1+2) ∧
    drop x (n+268)=Drain.base := by
  obtain ⟨w,t⟩ := Stage.unpack (d.trans Drain.copies)
  have v : Primed x n pulse (15*i) (Turn.lead false) := by
    have u := (At.take (a:=pulse) (b:=train pulse (endpoint b) j) h.rear).1
    refine ⟨rfl,(At.take (a:=pulse.take 4) (b:=pulse.drop 4) u).1,?_,h.marker⟩
    unfold past part
    rw [show 15*i%15=0 by omega,show 15*i/15=i by omega]
    exact h.ahead.1
  refine ⟨⟨Drain.throughFront hn v w,?_⟩,t⟩
  cases b
  · exact Drain.throughFull h.rear w
  exact passIdle h.rear w

theorem adjust (h : Pair x n (Turn.lead false) (endpoint b) i (j+3)) (d : drop x n=Drain.base) :
    Live (passes x 45) n (i+3) j b ∧ drop (passes x 45) n=Drain.base := by
  have e : train pulse (endpoint b) (j+3)=train pulse [] 3 ++ train pulse (endpoint b) j := by
    rw [Nat.add_comm j 3]
    generalize 3=r
    induction r with
    | zero => simp [train]
    | succ r ih => rw [Nat.succ_add,train,train,ih,List.append_assoc]
  have b := h.backward
  rw [e] at b
  obtain ⟨u,g⟩ := At.take b
  have len : (train pulse [] 3).length=45 := by rfl
  rw [len] at g
  rw [At,len] at u
  have time : steps (passes x 45) (15*(i+3))=steps x (15*i) := by
    rw [Nat.mul_add,Nat.add_comm (15*i),steps_add,cancel]
  refine ⟨⟨g,⟨?_,?_⟩,?_⟩,?_⟩
  · rw [time,Nat.mul_add,Profile.join,reverse_cancel,(AndWave.exactFront h.forward).1,
      u,append_train]
  · rw [time]
    exact (AndWave.exactFront h.forward).2
  · rw [time]
    exact h.forward.mark
  have q := Repeat.before (passes x 45) n 45
  rw [cancel,d,u] at q
  rw [←Repeat.unpacked (train pulse [] 3) (drop (passes x 45) n),←q,Guard.Stable.repeatable Drain.stable]


theorem step (hn : 2≤n) (h : Live x n i (j+1) b) (d : drop x n=Drain.base) :
    Live (passes x 45) (n+268) (i+15) j b ∧ drop (passes x 45) (n+268)=Drain.base := by
  obtain ⟨u,g⟩ := normal hn h d
  exact adjust u g

theorem run (hn : 2≤n) (h : Live x n i j b) (d : drop x n=Drain.base) (l : r≤j) :
    Live (passes x (45*r)) (n+268*r) (i+15*r) (j-r) b ∧
    drop (passes x (45*r)) (n+268*r)=Drain.base := by
  induction r with
  | zero => exact ⟨h,d⟩
  | succ r ih =>
    obtain ⟨u,g⟩ := ih (by omega)
    rw [show j-r=j-(r+1)+1 by omega] at u
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,passes_add,←Nat.add_assoc,
      ←Nat.add_assoc]
    exact step (by omega) u g

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Bridge
