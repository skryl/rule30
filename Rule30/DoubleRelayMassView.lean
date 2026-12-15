import Rule30.DoubleRelayMassTable

/-! Bounded progress at every source instruction and exact stationary acceptance. -/
namespace Rule30.Two.RelayMass
open RelayDigit (Job Active Ready board work)
open RelayRadix (Digit spin)
open Feedback.Five (detector)

variable {j : Job} {a : Digit} {d n t w : Nat} {x z : Row} {s r : Config PC}

theorem Path.head (p : Path s n r) (l : 0<n) :
    s.pc≠.stop ∧ Path (perform s) (n-1) r := by
  cases p with
  | nil => contradiction
  | more g b => exact ⟨g,b⟩

theorem Path.suffix (p : Path s n r) (l : t≤n) :
    Path (iterateSource perform s t) (n-t) r := by
  induction t generalizing s n with
  | zero => rw [iterateSource,Nat.sub_zero];exact p
  | succ t ih =>
    rw [iterateSource,show n-(t+1)=n-1-t by omega]
    exact ih (p.head (by omega)).2 (by omega)

inductive View : Config PC → Row → Prop where
  | part {j a d z t s} (v : Active tape j a d z) (l : j.done=false)
      (b : t<count j a)
      (path : Path s (count j a-t) (source j.next (j.apply tape a))) :
      View s (run z t)
  | endTest {j a d z} (v : Active tape j a d z) (l : j.done=true) :
      View (emptied a) z
  | stop {z} (event : detector.eventually z) : View ⟨.stop,0,0⟩ z
  | sink {z} (silent : ¬detector.eventually z) : View ⟨.sink,0,0⟩ z

theorem view (v : Active tape j a d z) : View (source j a) z := by
  cases l : j.done with
  | false => exact .part v l (duration _ _).1 (table _ _ l)
  | true => rw [(finalStep j a l).1];exact .endTest v l

theorem during (v : Active tape j a d z) (l : j.done=false) (b : t<count j a) :
    View (iterateSource perform (source j a) t) (run z t) :=
  .part v l b ((table _ _ l).suffix (Nat.le_of_lt b))

private theorem only (p : PC) (e : program p=.halt) : p=.stop := by
  cases p <;> simp [program] at e ⊢

private theorem halts (u : View s z) (l : stopped program s) : detector.eventually z := by
  cases u with
  | part _ _ b p => exact False.elim ((p.head (by omega)).1 (only _ l))
  | endTest => contradiction
  | stop a => exact a
  | sink => contradiction

theorem View.step (u : View s z) (l : ¬stopped program s) :
    ∃ t : Nat, 0<t ∧ t≤390 ∧ View (perform s) (run z t) ∧
      ∀ i<t, ¬detector.fires (run z i) := by
  cases u with
  | stop => exact False.elim (l rfl)
  | sink a =>
    refine ⟨1,by decide,by decide,.sink ?_,fun _ _ f => a ⟨_,f⟩⟩
    rintro ⟨t,e⟩;rw [← run_add] at e;exact a ⟨_,e⟩
  | @endTest j a d z v e =>
    obtain ⟨x,b,rfl⟩ := v
    refine ⟨1,by decide,by decide,?_,fun _ l => b.early (by unfold Job.duration;split <;> omega)⟩
    change View (finish a) _
    have f := RelayDigit.terminal b e
    unfold finish final
    split
    · rename_i g
      apply View.stop
      refine ⟨13*RelayDigit.extent j d+3,?_⟩
      rw [← run_add,f];exact ⟨by omega,g⟩
    rename_i g
    apply View.sink
    rintro ⟨t,s⟩;rw [← run_add,f] at s;exact g s.2
  | @part j a d z t s v e b p =>
    have limit : count j a≤j.duration ∧ j.duration≤390 := by
      have := duration j a;unfold Job.duration;split <;> omega
    have g := (p.head (by omega)).2
    obtain ⟨x,u,rfl⟩ := v
    by_cases r : t+1=count j a
    · rw [show count j a-t-1=0 by omega] at g
      have eq := g.reach
      rw [iterateSource] at eq
      refine ⟨j.duration-t,by omega,by omega,?_,?_⟩
      · rw [eq,← run_add,show t+(j.duration-t)=j.duration by omega]
        exact view (RelayDigit.Active.next (p:=tape) (q:=a) (d:=d) ⟨x,u,rfl⟩ e)
      intro i l;rw [← run_add];exact u.early (by omega)
    refine ⟨1,by decide,by decide,?_,?_⟩
    · rw [← run_add]
      exact .part ⟨x,u,rfl⟩ e (by omega) (by rw [show count j a-(t+1)=count j a-t-1 by omega];exact g)
    intro i l;rw [← run_add];exact u.early (by omega)

def simulation : Realizes program detector where
  Rel := View
  finish := halts
  advance v l := by
    obtain ⟨t,n,_,a,b⟩ := View.step v l
    exact ⟨t,n,a,b⟩

def row (w : Nat) (a : Digit) :=
  (RelayDigit.encoding tape).row (RelayDigit.input w a)

theorem entered (w : Nat) (a : Digit) (l : 0<w) : source (work w) a=entry w a := by
  cases w <;> first | contradiction | simp [source,entry,loading,work]

theorem correct (w : Nat) (a : Digit) (l : 0<w) :
    Halts (Two.step program) (stopped program) (entry w a) ↔
      detector.eventually (row w a) := by
  rw [← entered w a l]
  exact simulation.correct (view (RelayDigit.active tape w a))

end Rule30.Two.RelayMass
