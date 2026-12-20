import Rule30.BobbinRelayRailTwinStageLatch
import Rule30.BobbinRelayRailTwinStageLatchCapture
import Rule30.BobbinRelayRailTwinStageLatchWindow

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


/-! Move the measurement origin back by 23 pulses. This is a relation
between two representations of the same orbit. It does not impose
any new material beyond the already used record. -/
structure State (x : Tape) (n i j : Nat) (b : Bool) : Prop where
  front : Primed x n pulse (15*i) (Stage.marker b)
  back : At x n (history j b)
  valid : b=true → j=0

variable {x : Tape} {n i j : Nat} {b : Bool}

theorem shortTrace (h : At x n (history j b)) : trace x n 4=pulse.take 4 := by
  have t := early h
  by_cases e : fire j b=true
  · rw [if_pos e] at t
    exact (At.take (a:=pulse.take 4) (b:=(active.take 26).drop 4) t).1
  rw [if_neg e] at t
  exact (At.take (a:=pulse.take 4) (b:=common.drop 4) t).1

theorem cat (a : Trace) (r j : Nat) :
    train pulse a (r+j)=train pulse [] r ++ train pulse a j := by
  induction r with
  | zero => simp [train]
  | succ r ih => rw [Nat.succ_add,train,train,ih,List.append_assoc]

theorem adjust (f : Primed x n pulse (15*i) (Stage.marker b))
    (d : At x n (train pulse [] 23 ++ history j b)) (v : b=true → j=0) :
    State (passes x 345) n (i+23) j b := by
  obtain ⟨u,g⟩ := At.take d
  have l : (train pulse [] 23).length=345 := rfl
  rw [l] at g
  rw [At,l] at u
  have t : steps (passes x 345) (15*(i+23))=steps x (15*i) := by
    rw [Nat.mul_add,Nat.add_comm (15*i),steps_add,cancel]
  refine ⟨⟨rfl,shortTrace g,?_,by rw [t];exact f.mark⟩,g,v⟩
  rw [t,aligned,Nat.mul_add,Profile.join,reverse_cancel,f.train,aligned,u,append_train]

theorem restBack :
    train pulse [] 23 ++ history 0 true=train pulse (Stage.rear true) 24 :=
  (cat (Stage.rear true) 23 1).symm

theorem runSleep (hn : 2≤n) (h : State x n i 0 true) (w : Window x n 2932 record) :
    State (passes x 345) (n+2932) (i+155) 0 true := by
  apply adjust (FrontHigh.active hn h.front w) _ (fun _ => rfl)
  rw [restBack]
  exact BackHigh.active (i:=1) h.back w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch
