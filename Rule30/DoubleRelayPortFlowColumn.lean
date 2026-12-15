import Rule30.DoubleRelayPortFlow
import Rule30.DoubleTapePentPulsePackets
import Rule30.DoubleTapePentColumnAgreement

/-! Column laws for arbitrary recurrent table sequences. These depend on
a valid path of packets, with no constraints on what the labels mean. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Flow
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Beat (trace)
open PeriodTest.Pulse

variable {f : Commands} {s r : Nat → State} {b : Bool} {m : Nat}

def spliceColumn (f : Commands) (b : Bool) (m t : Nat) :=
  splice (input f b) (Serial.writeTime m) t (-535)

theorem Path.packets (h : Path f 0 (run (input f b) 663) s) :
    Packets (trace (input f b)) s := by
  intro i
  refine ⟨script f,i+1,_,h.written i,?_⟩
  intro t l u
  rw [trace,trace,←run_add,show Serial.writeTime i+(t-663)=6566*i+t by unfold Serial.writeTime;omega]

theorem Path.splicePackets (h : Path f 0 (run (input f b) 663) s)
    (a : Path f m (flip (run (input f b) (Serial.writeTime m))) r) :
    Packets (spliceColumn f b m) (fun i => if i<m then s i else r (i-m)) := by
  apply h.packets.replace (r:=r) (m:=m)
  · intro i lt t l u
    rw [spliceColumn,splice,if_pos (by unfold Serial.writeTime;omega)]
    rfl
  intro j
  refine ⟨script f,m+j+1,_,a j,?_⟩
  intro t l u
  rw [spliceColumn,splice,if_neg (by unfold Serial.writeTime;omega),
    show 6566*(m+j)+t-Serial.writeTime m=6566*j+(t-663) by unfold Serial.writeTime;omega,run_add]
  rfl

theorem Path.column (h : Path f 0 (run (input f b) 663) s) (t : Nat) :
    complete (trace (input f b)) t ↔ ∃ i,t=6566*i+6034 ∧ s i=0 :=
  h.packets.view.complete t

theorem Path.spliceColumnHits (h : Path f 0 (run (input f b) 663) s)
    (a : Path f m (flip (run (input f b) (Serial.writeTime m))) r) (t : Nat) :
    complete (spliceColumn f b m) t ↔
      (∃ i<m,t=6566*i+6034 ∧ s i=0) ∨ ∃ j,t=6566*(m+j)+6034 ∧ r j=0 := by
  rw [(h.splicePackets a).view.complete]
  constructor
  · rintro ⟨i,d,u⟩
    split at u
    · exact .inl ⟨i,by assumption,d,u⟩
    exact .inr ⟨i-m,by rwa [Nat.add_sub_of_le (by omega)],u⟩
  rintro (⟨i,l,d,u⟩|⟨j,d,u⟩)
  · exact ⟨i,d,by rw [if_pos l];exact u⟩
  exact ⟨m+j,d,by rw [if_neg (by omega),Nat.add_sub_cancel_left];exact u⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Flow
