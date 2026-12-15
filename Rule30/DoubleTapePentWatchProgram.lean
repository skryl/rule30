import Rule30.DoubleTapePentWatchGuard

/-! Three aligned passes produce one transition and one opportunity
to report, including for nonperiodic infinite sequences. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


abbrev Program := Nat → Instruction

def stream (p : Program) : Stream := fun j =>
  let a := p (j/3)
  if j%3=0 then sample a.enabled else if j%3=1 then a.first.loop else a.last.loop

def row (p : Program) (q : State) := Stream.input (stream p) q
def state (p : Program) (q : State) (i : Nat) := Stream.state (stream p) q (3*i)

theorem length (p : Program) (j : Nat) : (stream p j).device.cost=10 := by
  unfold stream
  dsimp only
  split
  · exact cost _
  split
  · exact (p _).first.length
  exact (p _).last.length

theorem clock (p : Program) (j : Nat) : Stream.clock (stream p) j=6566*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Stream.clock,Loop.period,length,ih,Nat.mul_succ]
    rfl

theorem at_slot (p : Program) (q : State) (j : Nat) :
    Site (run (row p q) (6566*j)) (stream p j) (Stream.state (stream p) q j) := by
  have a := (Stream.execute (stream p) q j).1
  rw [clock] at a
  exact site a.prepared a.2 (length _ _)

theorem first (p : Program) (i : Nat) : stream p (3*i)=sample (p i).enabled := by
  simp [stream]

theorem second (p : Program) (i : Nat) : stream p (3*i+1)=(p i).first.loop := by
  simp only [stream,show (3*i+1)/3=i by omega,show (3*i+1)%3=1 by omega]
  rfl

theorem third (p : Program) (i : Nat) : stream p (3*i+2)=(p i).last.loop := by
  simp only [stream,show (3*i+2)/3=i by omega,show (3*i+2)%3=2 by omega]
  rfl

theorem step (p : Program) (q : State) (i : Nat) :
    state p q (i+1)=(p i).action (state p q i) := by
  unfold state
  rw [Nat.mul_succ, Stream.state,Stream.state,Stream.state,first,second,third]
  rfl

theorem aligned (p : Program) (q : State) (t : Nat) (h : alarm.fires (run (row p q) t)) :
    t=6566*(t/6566) := by
  have b := at_slot p q (t/6566+1)
  rw [Nat.mul_succ,run_add] at b
  have v := (at_slot p q (t/6566)).aligned b (by omega : t%6566<6566)
  rw [←run_add,Nat.div_add_mod] at v
  have := v h
  omega

theorem enabled (p : Program) (q : State) (i : Nat) :
    alarm.fires (run (row p q) (19698*i)) ↔ (p i).enabled=true ∧ state p q i=0 := by
  have a := at_slot p q (3*i)
  rw [first,←Nat.mul_assoc] at a
  cases e : (p i).enabled
  · rw [e,sample] at a
    exact iff_of_false (a.miss (by rw [table_next];decide)) (by simp)
  rw [e,sample] at a
  exact a.detect.trans (by simp [state])

theorem report (p : Program) (q : State) (t : Nat) :
    alarm.fires (run (row p q) t) ↔ ∃ i,t=19698*i ∧ (p i).enabled=true ∧ state p q i=0 := by
  constructor
  · intro h
    have e := aligned p q t h
    let i := t/6566/3
    have a : t/6566=3*i ∨ t/6566=3*i+1 ∨ t/6566=3*i+2 := by unfold i;omega
    have v := at_slot p q (t/6566)
    rw [←e] at v
    rcases a with k|k|k
    · have u : t=19698*i := by omega
      exact ⟨i,u,(enabled p q i).mp (u ▸ h)⟩
    · rw [k,second] at v
      exact False.elim (v.miss (p i).first.guard h)
    rw [k,third] at v
    exact False.elim (v.miss (p i).last.guard h)
  rintro ⟨i,rfl,w⟩
  exact (enabled p q i).mpr w

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
