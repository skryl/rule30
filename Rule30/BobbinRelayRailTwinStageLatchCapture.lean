import Rule30.BobbinRelayRailTwinStageLatch
import Rule30.BobbinRelayRailTwinStageLatchFront

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


/-! The low rear marker causes an actual loss of the live front train.
Only four known input periods are needed. -/
set_option maxRecDepth 24000
set_option maxHeartbeats 40000000

variable {x : Tape} {n i j : Nat} {a : Bool}

theorem aligned (k : Nat) : past pulse (15*k)=train pulse [] k := by
  unfold past part
  rw [show 15*k%15=0 by omega,show 15*k/15=k by omega];rfl

theorem firstFour (h : Primed x n pulse (15*i) (Stage.marker a)) (l : 4≤i) :
    Future x n (train pulse [] 4).reverse := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  have t := h.train
  rw [aligned,Nat.mul_add,steps_add,Nat.add_comm (15*4),Profile.join,reverse_cancel,
    Nat.add_comm 4,append_train] at t
  rw [Future,List.length_reverse,List.reverse_reverse]
  exact (List.append_inj t (by rw [size,train_len];rfl)).2

theorem frontSpecial (hn : 2≤n) (l : 4≤i) (h : Primed x n pulse (15*i) (Stage.marker a))
    (w : Window x n 2932 special.testBit)
    (u : At x (n+2932) (train pulse (Stage.rear true) 24)) :
    Primed x (n+2932) pulse (15*132) (Stage.marker true) := by
  have e : examine 2930 special (trace x n 4) (train pulse [] 4).reverse
      (length132.reverse ++ Stage.marker true)=true := by
    have z (v : Trace) :
        examine 2930 special v (train pulse [] 4).reverse (length132.reverse ++ Stage.marker true)=
        examine 2930 special [] (train pulse [] 4).reverse (length132.reverse ++ Stage.marker true) := by rfl
    rw [z]
    exact cleared
  obtain ⟨q,g⟩ := Live.split (examine_ok hn w rfl (firstFour h l) e)
  have p := (At.take (a:=pulse) (b:=train pulse (Stage.rear true) 23) u).1
  refine ⟨rfl,(At.take (a:=pulse.take 4) (b:=pulse.drop 4) p).1,?_,?_⟩
  · rw [aligned]
    exact q
  exact g

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch
