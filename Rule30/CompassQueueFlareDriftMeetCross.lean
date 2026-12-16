import Rule30.CompassQueueFlareDriftMeetPair

/-! At the first meeting on lap 2p, the pair still reads 01. The raw key on the following command is 8, whereas the live key would have been 0. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Meet
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t : Nat}

theorem moved (x : Row) (d j : Int) : key (slide x d) j=key x (j+d) := by
  rw [key,key,slide,slide,slide,slide,show j-13+d=j+d-13 by omega,
    show j-11+d=j+d-11 by omega,show j+1+d=j+d+1 by omega]

theorem Sent.crossing (s : Sent x p) (l : 0<p) :
    key (run x (lap (2*p))) (rail (2*p))=15 ∧
    key (run x (lap (2*p)+1)) (rail (2*p)+1)=8 := by
  let d := rail (2*p)+1
  have u := s.leaves.flight (22*p-2)
  rw [←run_add,show 33+26*(22*p-2)=lap (2*p)-19 by unfold lap;omega,
    show Mill.base (station p)-13*↑(22*p-2:Nat)=9+d by
      unfold Mill.base station d rail lap;omega,
    decide_eq_false (by omega : (22*p-2)%2≠1),Bool.false_xor] at u
  have h : Cut.PulseAt (slide (run x (lap (2*p)-19)) d) 9 false := by
    rw [Cut.PulseAt,slideWord]
    refine ⟨?_,u.2⟩
    intro j b
    rw [slide,u.1 _ (by omega)]
    congr 1;omega
  have z := raw (Cut.contact h)
  rw [slideRun,slideRun,moved,moved,←run_add,←run_add,
    Nat.sub_add_cancel (by unfold lap;omega : 19≤lap (2*p)),
    show lap (2*p)-19+20=lap (2*p)+1 by unfold lap;omega,
    show -1+d=rail (2*p) by unfold d;omega,Int.zero_add] at z
  exact z

theorem Sent.intercept (s : Sent x p) (l : 0<p) :
    let t := lap (2*p)
    let j := rail (2*p)
    view (run x t) j=Duet.start false true ∧
    view (run x (t+1)) (j+1)=decode true 8 ∧
    run x (t+11) (j-4)=true ∧ Quiet (after x 0 p) ∧
    First (double (trace x 2)) (due (2*p)) := by
  obtain ⟨a,b⟩ := s.crossing l
  obtain ⟨c,d,_⟩ := position p
  have e := s.high (q:=0) l (by omega)
  rw [pointValue,d,c] at e
  refine ⟨?_,?_,e,s.veto l (by omega),?_⟩
  · have z := s.arrives.1 (lap (2*p)) (by unfold lap endTime;omega)
    rw [trace,clock,same (j:=40) (by unfold lap;omega)] at z
    rw [view,a,z];rfl
  · have z := s.arrives.1 (lap (2*p)+1) (by unfold lap endTime;omega)
    rw [trace,clock,same (j:=79) (by unfold lap;omega)] at z
    rw [view,b,z];rfl
  rw [show due (2*p)=endTime p by unfold due endTime;omega]
  exact s.arrives.first

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Meet
