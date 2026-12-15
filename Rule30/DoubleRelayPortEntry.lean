import Rule30.DoubleRelayPortFlow

/-!
An identity pass loads an arbitrary station label. The common
following command stream has the same packet interface as Flow.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Flow
open Two.Feedback
open Five.Guarded (after_after)

def board (f : Commands) : Stream
  | 0 => table id
  | i+1 => table (f i)
def install (f : Commands) (q : State) := Stream.input (board f) q

variable {f : Commands} {q : State} {s : Nat → State}

theorem cost (f : Commands) : Flash.Regular 10 (board f) := by
  rintro (_|i)
  · rw [board,table];exact Five.Device.cost_map _
  exact regular f (i+1)

theorem tail (f : Commands) : Stream.tape (board f) 1=Stream.tape (script f) 1 := by
  have e (i n : Nat) :
      Stream.build (board f) (i+1) n=Stream.build (script f) (i+1) n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [Stream.build,Stream.build,ih];rfl
  funext j
  exact congrFun (e 0 _) j

theorem start (f : Commands) (q : State) : Gate f 0 (run (install f q) 663) q := by
  have h := Stream.start (board f) q
  have g := (board f 0).device.run (Loop.released (p:=board f 0) h.prepared h.2)
  change Five.Held (Recurrent.frame (port (install f q) 41) (board f 0).device.cost)
    (supply (board f 0).drift (Stream.tape (board f) 1))
      ((board f 0).device.action (label q)) at g
  rw [Loop.drift,cost f 0,tail,at533,Three.Cards.recurrent_after,after_after] at g
  have e : (board f 0).device.action (label q)=encode q := by
    rw [board,table,Five.Device.apply_map,unlabel];rfl
  rw [e] at g
  rw [Gate,align,Three.Cards.run_after,after_after]
  exact g

theorem Path.received (h : Path f 0 (run (install f q) 663) s) (n : Nat) :
    Gate f n (run (install f q) (Serial.writeTime n)) (s n) := by
  have e := h n
  rwa [Nat.zero_add,←run_add,Nat.add_comm] at e

theorem Path.detect (h : Path f 0 (run (install f q) 663) s) (p : State) (t : Nat) :
    (alarm p).fires (run (install f q) t) ↔ ∃ n, t=Serial.seenTime n ∧ s n=p := by
  by_cases l : t<663
  · refine iff_of_false ?_ (by rintro ⟨n,e,_⟩;unfold Serial.seenTime at e;omega)
    have e := (start f q).seen
    rw [←run_add] at e
    exact fun a => absurd ((e.window (by omega) (by omega)).mp a).1 (by omega)
  rw [show t=663+(t-663) by omega,run_add,h.events]
  unfold Serial.seenTime
  exact ⟨fun ⟨n,u,v⟩ => ⟨n,by omega,v⟩,fun ⟨n,u,v⟩ => ⟨n,by omega,v⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Flow
