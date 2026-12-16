import Rule30.DoubleRelayKillPinHeads
import Rule30.DoubleTapePentPulsePackets

/-!
A low or high contact can be replaced at one cell, with the rest
of the program fixed. The emitted packet starts the alternative
valid suffix. The four-sample column law includes every window
straddling that single intervention.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
open Serial (writeTime seenTime returnTime)
open PeriodTest.Pulse (Packets complete)
set_option Elab.async false

def edited (x : Row) (n t : Nat) :=
  if t<time n then run x t else run (toggle (run x (time n))) (t-time n)
def leave (x : Row) (n : Nat) := run (toggle (run x (time n))) 4
def column (x : Row) (n t : Nat) := edited x n t (-535)

theorem changed (x : Row) (n : Nat) (j : Int) :
    edited x n (time n) j≠run x (time n) j ↔ j= -303 := by
  rw [edited,if_neg (by omega),Nat.sub_self,run,one]

variable {s : Supply} {f : Renew.Route} {z w : Bits} {n : Nat} {b : Bool}

theorem switch (e : result s f z n=act b) :
    let x := input s f z
    run x (time n) (-303)=b ∧ run (toggle (run x (time n))) 2 (-301)=(!b) ∧
      Flow.Gate (command s f) n (leave x n) (act (!b)) := by
  cases n with
  | zero =>
    rw [first] at e
    dsimp only [input]
    rw [e]
    exact startGate _ _
  | succ n =>
    have v := gate (written s f z n) ((recurrence _ _ _ _).trans e)
    rw [←run_add,show writeTime n+6562=time (n+1) by unfold writeTime time;omega] at v
    exact v

theorem reroute (e : result s f z n=act b) (v : result s f w n=act (!b)) :
    Flow.Path (command s f) n (leave (input s f z) n) (fun j => result s f w (n+j)) := by
  apply Flow.Gate.path
  · rw [Nat.add_zero,v];exact (switch e).2.2
  exact fun j => recurrence _ _ _ _

theorem after (x : Row) (n t : Nat) (l : writeTime n≤t) :
    edited x n t=run (leave x n) (t-writeTime n) := by
  rw [edited,if_neg (by unfold time;unfold writeTime at l;omega),leave,←run_add,
    show 4+(t-writeTime n)=t-time n by unfold time writeTime at *;omega]

theorem shared (e : result s f z n=act b) (v : result s f w n=act (!b)) (i : Nat)
    (j : Int) (l : j< -2) :
    let x := input s f z
    let u := returnTime (n+i)
    edited x n u j=run x u j := by
  dsimp only
  have a := reroute e v i
  rw [after _ _ _ (by unfold writeTime returnTime;omega),
    show returnTime (n+i)-writeTime n=6566*i+5903 by unfold writeTime returnTime;omega,
    show returnTime (n+i)=writeTime (n+i)+5903 by unfold writeTime returnTime;omega,
    run_add,run_add]
  exact a.common (written _ _ _ _) j l

theorem packets (s : Supply) (f : Renew.Route) (z : Bits) :
    Packets (Beat.trace (input s f z)) (result s f z) := by
  intro i
  refine ⟨Flow.script (command s f),i+1,_,written _ _ _ _,?_⟩
  intro t l u
  rw [Beat.trace,Beat.trace,←run_add,show writeTime i+(t-663)=6566*i+t by unfold writeTime;omega]

theorem detector (s : Supply) (f : Renew.Route) (z : Bits) (t : Nat) :
    complete (Beat.trace (input s f z)) t ↔
      ∃ i,t=6566*i+6034 ∧ Renew.spin f z (i/turns s.later)=none := by
  rw [(packets _ _ _).view.complete]
  simp only [stopped]

theorem halts (s : Supply) (f : Renew.Route) (z : Bits) :
    (∃ t,complete (Beat.trace (input s f z)) t) ↔
      Halts CTS.next CTS.halted (CTS.initial (Renew.tag s.later f) (start s.initial z)) := by
  rw [Renew.halts]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨i,_,e⟩ := (detector _ _ _ _).mp h
    exact ⟨_,e⟩
  rintro ⟨k,e⟩
  exact ⟨_,(detector _ _ _ _).mpr ⟨index s k 0,rfl,by rwa [(clock _ _ _ (positive _)).1]⟩⟩

theorem newPackets (e : result s f z n=act b) (v : result s f w n=act (!b)) :
    Packets (column (input s f z) n)
      (fun i => if i<n then result s f z i else result s f w i) := by
  intro i
  dsimp only
  by_cases l : i<n
  · rw [if_pos l]
    obtain ⟨p,r,x,d,g⟩ := packets s f z i
    refine ⟨p,r,x,d,?_⟩
    intro t lo hi
    rw [column,edited,if_pos (by unfold time;omega)]
    exact g _ lo hi
  rw [if_neg l]
  have a := reroute e v (i-n)
  dsimp only at a
  rw [Nat.add_sub_of_le (by omega)] at a
  refine ⟨Flow.script (command s f),i+1,_,a,?_⟩
  intro t lo hi
  rw [column,after _ _ _ (by unfold writeTime;omega),
    show 6566*i+t-writeTime n=6566*(i-n)+(t-663) by unfold writeTime;omega,run_add]
  rfl

theorem changedDetector (e : result s f z n=act b) (v : result s f w n=act (!b)) (t : Nat) :
    complete (column (input s f z) n) t ↔ ∃ i,t=6566*i+6034 ∧
      Renew.spin f (if i<n then z else w) (i/turns s.later)=none := by
  rw [(newPackets e v).view.complete]
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  split <;> exact stopped _ _ _ _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
