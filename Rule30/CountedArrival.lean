import Rule30.CountedProgram
import Rule30.TritProgram

/-!
A fixed eight-cell detector can watch every tick, including the whole
transport interval. A long enough packet train separates the detector
from the interface until the computed state enters the trit machine.
-/
namespace Rule30.Counted
open Packet Watched.Control.Twelve TritLatch

variable {r y : Row} {j : Int} {w : Nat → Fin 3} {n x m f d t : Nat}
  {b q : Bool} {s : Fin 3}

private theorem join_time (e : f%12=0)
    (early : ∀ t<f, Crossing (run r t) (f+d-t) t)
    (later : Approaches (run r f) d) : Approaches r (f+d) := by
  intro t ht
  by_cases a : t<f
  · exact early t a
  obtain ⟨k,rfl⟩ : ∃ k,t=f+k := ⟨t-f,by omega⟩
  rw [run_add,show f+d-(f+k)=d-k by omega]
  have v := later k (by omega)
  unfold Crossing Edge phasePair
  rw [Nat.add_mod,e,Nat.zero_add,Nat.mod_mod]
  exact v

theorem passing (h : Tape r j w) (far : 221≤j)
    (align : j+f=origin m) (ht : t<216) :
    Crossing (run r t) (f+216*m-t) t := by
  unfold origin at align
  obtain ⟨k,rfl⟩ : ∃ k,m=k+1+1 := ⟨m-2,by omega⟩
  have v := earlier (c:=w (k+1)) (s:=w k) (h.two k) ht
  rw [offset,show j-326*(↑(k+1:Nat)+1)+↑t=1-↑(f+216*(k+1+1)-t:Nat) by omega] at v
  refine ⟨v,?_⟩
  intro _ _ z eq hit
  exact Material.quiet h far ht z (fun i hi => eq i (by omega)) hit

theorem Staged.approach (h : Staged r j n b x w) (odd : x.testBit 0=true)
    (far : 221≤j) (align : j+time n b=origin m)
    (ready : trit.Ready (run r (time n b)) (origin m) s w) :
    Approaches r (time n b+216*m) := by
  induction n generalizing j x r with
  | zero =>
    refine join_time (by cases b <;> decide) ?_ (approaches m ready)
    intro t ht
    exact passing h.tape far align (by cases b <;> simp [time,delay] at ht <;> omega)
  | succ n ih =>
    have early {u : Nat} := passing (t:=u) h.tape far align
    rw [time_next,Nat.add_assoc]
    rw [time_next,Int.natCast_add,←Int.add_assoc] at align
    rw [time_next,run_add] at ready
    refine join_time (by decide) ?_ (ih (h.next odd) (active odd 2) (by omega) align ready)
    intro t ht
    rw [←Nat.add_assoc,←time_next]
    exact early (by omega)

theorem observed (h : Staged y j n b x w) (odd : x.testBit 0=true)
    (far : 221≤j) (align : j+time n b=origin m)
    (ready : trit.Ready (run y (time n b)) (j+time n b) s w)
    (ctrl : Controller r (time n b+216*m) 0)
    (same : Same r y (time n b+216*m)) (accept : trit.advance s w m=stateBit q)
    (t : Nat) :
    let stop := time n b+216*m+21
    pulse.fires (run r t) ↔ stop≤t ∧ (t-stop)%17=0 ∧ q=true := by
  rw [align] at ready
  have a := h.approach odd far align ready
  have p := TritLatch.terminal ctrl same a
  dsimp only
  by_cases lt : t<time n b+216*m
  · simp [waiting ctrl same a lt,show ¬time n b+216*m+21≤t by omega]
  have u := same.run (t:=time n b) (by omega)
  rw [show time n b+216*m-time n b=216*m by omega] at u
  have v := arrival u ready
  rw [←run_add,accept] at v
  have ans := dock p v (t-(time n b+216*m))
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt lt),Nat.sub_sub,
    show 21≤t-(time n b+216*m) ↔ time n b+216*m+21≤t by omega] at ans
  exact ans

end Rule30.Counted
