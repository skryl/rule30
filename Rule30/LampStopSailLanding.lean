import Rule30.LampStopSailExit

/-!
The changed cursor still presents a valid entrance at every tick
of the last flight. The alarm can be watched continuously through
the entire approach and all subsequent ticks.
-/
namespace Rule30.LampStop.Sail
open Packet TritLatch
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {x : Row} {p : Bool} {t : Nat}

theorem coast (w : Has x (-213) 339 (changed p)) (u : t%12=2)
    (c : Controller x 214 t) (k : Nat) (l : k≤214) :
    Controller (run x k) (214-k) (t+k) := by
  induction k with
  | zero => exact c
  | succ k ih =>
    have r := ih (by omega)
    rw [show 214-k=214-(k+1)+1 by omega] at r
    have e := (remainder w (approachOK p) (r:=k) (by omega)).1
    rw [show 214-k=214-(k+1)+1 by omega] at e
    have q : Edge (run x k) (1-↑(214-(k+1)+1:Nat)) (t+k) := by
      unfold Edge phasePair at *
      rw [show (t+k)%12=(216-(214-(k+1)+1))%12 by omega]
      exact e
    rw [run,Nat.add_succ]
    exact r.next q

theorem arrive (w : Has x (-213) 339 (changed p)) (u : t%12=2)
    (c : Controller x 214 t) : Latched.Program (run x 214) linker := by
  have a := coast w u c 214 (Nat.le_refl _)
  rw [Nat.sub_self] at a
  exact a.terminal

theorem clean (w : Has x (-213) 339 (changed p)) (u : t%12=2)
    (c : Controller x 214 t) (k : Nat) (l : k<214) : ¬pulse.fires (run x k) := by
  have a := arrive w u c
  by_cases f : 214-k=1
  · exact TritLatch.before (by rw [←show k+1=214 by omega] at a;exact a)
  by_cases g : 214-k=3
  · exact before_three (by rw [←run_add,show k+3=214 by omega];exact a)
  exact (remainder w (approachOK p) l).2 (by omega) g _ (fun _ _ => rfl)

theorem control (w : Has x (-213) 339 (changed p)) (u : t%12=2)
    (c : Controller x 214 t) (k : Nat) :
    pulse.fires (run x k) ↔ 235≤k ∧ (k-235)%17=0 ∧ p=true := by
  by_cases a : k<214
  · exact iff_of_false (clean w u c k a) (by omega)
  have g := dock (arrive w u c) (reversing w) (k-214)
  rw [←run_add,show 214+(k-214)=k by omega,Nat.sub_sub,
    show 21≤k-214 ↔ 235≤k by omega] at g
  exact g

end Rule30.LampStop.Sail
