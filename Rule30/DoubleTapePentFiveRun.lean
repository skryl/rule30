import Rule30.DoubleTapePentFiveDetector
import Rule30.DoubleRelayPortFlowColumn

/-! The uniform five-way reader also applies across a changed packet,
even if the detector window crosses the intervention. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.FiveRead
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Relay
variable {f : Relay.Flow.Commands} {s r : Nat → State} {b : Bool} {m : Nat}

theorem track (h : Relay.Flow.Path f 0 (run (Relay.Flow.input f b) 663) s) :
    Emissions (run (Relay.Flow.input f b)) s := by
  intro i
  refine ⟨Relay.Flow.script f,i+1,_,h.written i,?_⟩
  intro t l u
  rw [←run_add,show Serial.writeTime i+(t-663)=6566*i+t by unfold Serial.writeTime;omega]

theorem edited (h : Relay.Flow.Path f 0 (run (Relay.Flow.input f b) 663) s)
    (a : Relay.Flow.Path f m (flip (run (Relay.Flow.input f b) (Serial.writeTime m))) r) :
    Emissions (Relay.splice (Relay.Flow.input f b) (Serial.writeTime m))
      (fun i => if i<m then s i else r (i-m)) := by
  intro i
  dsimp only
  by_cases e : i<m
  · rw [if_pos e]
    obtain ⟨p,n,x,v,z⟩ := track h i
    refine ⟨p,n,x,v,?_⟩
    intro t l u
    rw [Relay.splice,if_pos (by unfold Serial.writeTime;omega)]
    exact z _ l u
  rw [if_neg e]
  refine ⟨Relay.Flow.script f,m+(i-m)+1,_,a (i-m),?_⟩
  intro t l u
  rw [Relay.splice,if_neg (by unfold Serial.writeTime;omega),←run_add,
      show 6566*i+t-Serial.writeTime m=6566*(i-m)+(t-663) by unfold Serial.writeTime;omega]

theorem afterEdit (h : Relay.Flow.Path f 0 (run (Relay.Flow.input f b) 663) s)
    (a : Relay.Flow.Path f m (flip (run (Relay.Flow.input f b) (Serial.writeTime m))) r) (q : State) (t : Nat) :
    complete q (read (Relay.splice (Relay.Flow.input f b) (Serial.writeTime m))) t ↔
      (∃ i<m,t=6566*i+6069 ∧ s i=q) ∨ ∃ j,t=6566*(m+j)+6069 ∧ r j=q := by
  rw [(edited h a).view.events]
  constructor
  · rintro ⟨i,d,u⟩
    split at u
    · exact .inl ⟨i,by assumption,d,u⟩
    exact .inr ⟨i-m,by rwa [Nat.add_sub_of_le (by omega)],u⟩
  rintro (⟨i,l,d,u⟩|⟨j,d,u⟩)
  · exact ⟨i,d,by rw [if_pos l];exact u⟩
  exact ⟨m+j,d,by rw [if_neg (by omega),Nat.add_sub_cancel_left];exact u⟩

theorem beforeReturn {p : Stream} (h : Flash.Regular 10 p) (r q : State) (t : Nat) :
    complete q (read (run (Stream.input p r))) t ↔
      (∃ i,t+497=6566*(i+1)) ∧ Pent.read (run (Stream.input p r) (t+497))=q := by
  rw [events h]
  constructor
  · rintro ⟨i,e,v⟩
    have a := (Stream.execute p r (i+1)).1.2.readout
    rw [h.clock] at a
    exact ⟨⟨i,by omega⟩,by rw [show t+497=6566*(i+1) by omega];exact a.trans v⟩
  rintro ⟨⟨i,e⟩,v⟩
  have a := (Stream.execute p r (i+1)).1.2.readout
  rw [h.clock] at a
  rw [e] at v
  exact ⟨i,by omega,a.symm.trans v⟩

theorem clock {p : Stream} (h : Flash.Regular 10 p) (r q : State) (t : Nat) :
    complete q (read (run (Stream.input p r))) t ↔
      ∃ u,t=u+4951 ∧ (Flash.alarm 10 q).fires (run (Stream.input p r) u) := by
  rw [events h]
  constructor
  · rintro ⟨i,d,e⟩
    exact ⟨6566*i+1118,by omega,(Flash.live h (by decide) r q _).mpr ⟨i,rfl,e⟩⟩
  rintro ⟨u,d,g⟩
  obtain ⟨i,v,e⟩ := (Flash.live h (by decide) r q u).mp g
  change u=6566*i+1118 at v
  exact ⟨i,by omega,e⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.FiveRead
