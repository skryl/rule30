import Rule30.ForwardLoomB75StrikeSupply

namespace Rule30.ForwardLoom.B75.Strike
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

open Meter (slot good)

variable {x : Row} {m : Slot}

theorem Ready.silent (g : Ready x m) (t : Nat) : ¬alarm.fires (run x t) := by
  induction t using Nat.strongRecOn generalizing x m with
  | ind t ih =>
  by_cases h : t<524288
  · have a := g.allTicks false t h
    rw [Contact.quiet g] at a
    intro v
    exact Bool.false_ne_true ((marks m false).mp (a.mp v).2).1
  rw [show t=524288+(t-524288) by omega,run_add]
  exact ih _ (by omega) g.pass

theorem Ready.sounded (g : Ready x m) (b : Bool) (t : Nat) :
    alarm.fires (run (pin x b) t) ↔ t=959 ∧ signal m b := by
  by_cases h : t<524288
  · exact g.allTicks b _ h
  have a := (g.step b).silent (t-524288)
  rw [←run_add,show 524288+(t-524288)=t by omega] at a
  exact iff_of_false a (by omega)

theorem Base.silent (g : Base x m) (t : Nat) : ¬alarm.fires (run x t) := by
  by_cases h : t<19
  · exact g.early h
  rw [show t=19+(t-19) by omega,run_add]
  exact g.contact.silent _

theorem Ready.wait (g : Ready x (slot 0)) (n : Nat) :
    Ready (run x (524288*n)) (slot n) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    rw [Nat.mul_succ,run_add,←Meter.slot_next]
    exact ih.pass

theorem Ready.resetMore (g : Ready x m) (n : Nat) :
    Ready (run (pin x true) (524288*(n+1))) (slot (n+1)) := by
  induction n with
  | zero => exact g.step true
  | succ n ih =>
    rw [Nat.mul_succ,run_add,←Meter.slot_next]
    exact ih.pass

theorem Ready.reset (g : Ready x m) (d : Nat) (l : 0<d) (h : 524288 ∣ d) :
    Ready (run (pin x true) d) (slot (d/524288)) := by
  obtain ⟨n,rfl⟩ := h
  rw [Nat.mul_div_cancel_left _ (by decide : 0<524288)]
  cases n with
  | zero => omega
  | succ n => exact g.resetMore n

theorem Ready.read {d : Nat} (g : Ready x (slot (d/524288))) (h : 524288 ∣ d) (t : Nat) :
    alarm.fires (run (pin x true) t) ↔ t=959 ∧ good d := by
  rw [g.sounded,marks,eq_self,true_and]
  have a : (524288*(slot (d/524288)).val)%7=d%7 := by
    change (524288*(d/524288%7))%7=d%7
    rw [Nat.mul_mod_mod,Nat.mul_div_cancel' h]
  unfold good
  rw [a]

end Rule30.ForwardLoom.B75.Strike
