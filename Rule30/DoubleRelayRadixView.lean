import Rule30.DoubleRelayRadixTable

/-!
The same finite stationary receiver works for all 4^8 correction
tables, all terminal acceptance bits, and any starting value at
least four. Each source instruction moves forward 1 to 390 ticks.
-/
namespace Rule30.Two.RelayRadix
open RelayDigit (Job Active Ready board work)
open Feedback.Five (detector)

variable {h : Table} {j : Job} {a : Digit} {d n t w : Nat} {x z : Row} {s r : Config PC}

theorem Path.head {out : Digit} (p : Path h out s n r) (l : 0<n) :
    s.pc≠.stop ∧ Path h out (perform h s) (n-1) r := by
  cases p with
  | nil => contradiction
  | more g _ b => exact ⟨g,b⟩

theorem Path.suffix {out : Digit} (p : Path h out s n r) (l : t≤n) :
    Path h out (iterateSource (perform h) s t) (n-t) r := by
  induction t generalizing s n with
  | zero => rw [iterateSource,Nat.sub_zero];exact p
  | succ t ih =>
    rw [iterateSource,show n-(t+1)=n-1-t by omega]
    exact ih (p.head (by omega)).2 (by omega)

inductive View (h : Table) : Config PC → Row → Prop where
  | part {j a d z t s} (v : Active (compile h) j a d z) (l : j.done=false)
      (b : t<count h j a)
      (path : Path h (j.apply (compile h) a) s (count h j a-t) (source j.next (j.apply (compile h) a))) :
      View h s (run z t)
  | endTest {j a d z} (v : Active (compile h) j a d z) (l : j.done=true) :
      View h (emptied a) z
  | stop {z} (event : detector.eventually z) : View h ⟨.stop,0,0⟩ z
  | sink {z} (silent : ¬detector.eventually z) : View h ⟨.sink,0,0⟩ z

theorem view (v : Active (compile h) j a d z) : View h (source j a) z := by
  cases l : j.done with
  | false => exact .part v l (duration _ _ _).1 (table _ _ _ l)
  | true => rw [(finalStep h j a l).1];exact .endTest v l

theorem during (v : Active (compile h) j a d z) (l : j.done=false) (b : t<count h j a) :
    View h (iterateSource (perform h) (source j a) t) (run z t) :=
  .part v l b ((table _ _ _ l).suffix (Nat.le_of_lt b))

private theorem only (p : PC) (e : program h p=.halt) : p=.stop := by
  cases p <;> simp [program] at e ⊢

private theorem halts (u : View h s z) (l : stopped (program h) s) : detector.eventually z := by
  cases u with
  | part _ _ b p => exact False.elim ((p.head (by omega)).1 (only _ l))
  | endTest => contradiction
  | stop a => exact a
  | sink => contradiction

theorem View.step (u : View h s z) (l : ¬stopped (program h) s) :
    ∃ t : Nat, 0<t ∧ t≤390 ∧ View h (perform h s) (run z t) ∧
      ∀ i<t, ¬detector.fires (run z i) := by
  cases u with
  | stop => exact False.elim (l rfl)
  | sink a =>
    refine ⟨1,by decide,by decide,.sink ?_,fun _ _ f => a ⟨_,f⟩⟩
    rintro ⟨t,e⟩;rw [← run_add] at e;exact a ⟨_,e⟩
  | @endTest j a d z v e =>
    obtain ⟨x,b,rfl⟩ := v
    refine ⟨1,by decide,by decide,?_,fun _ l => b.early (by unfold Job.duration;split <;> omega)⟩
    change View h (finish h a) _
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
    have limit : count h j a≤j.duration ∧ j.duration≤390 := by
      have := duration h j a;unfold Job.duration;split <;> omega
    have g := (p.head (by omega)).2
    obtain ⟨x,u,rfl⟩ := v
    by_cases r : t+1=count h j a
    · rw [show count h j a-t-1=0 by omega] at g
      have eq := g.reach
      rw [iterateSource] at eq
      refine ⟨j.duration-t,by omega,by omega,?_,?_⟩
      · rw [eq,← run_add,show t+(j.duration-t)=j.duration by omega]
        exact view (RelayDigit.Active.next (p:=compile h) (q:=a) (d:=d) ⟨x,u,rfl⟩ e)
      intro i l;rw [← run_add];exact u.early (by omega)
    refine ⟨1,by decide,by decide,?_,?_⟩
    · rw [← run_add]
      exact .part ⟨x,u,rfl⟩ e (by omega) (by rw [show count h j a-(t+1)=count h j a-t-1 by omega];exact g)
    intro i l;rw [← run_add];exact u.early (by omega)

def simulation (h : Table) : Realizes (program h) detector where
  Rel := View h
  finish := halts
  advance v l := by
    obtain ⟨t,n,_,a,b⟩ := View.step v l
    exact ⟨t,n,a,b⟩

def row (h : Table) (w : Nat) (a : Digit) :=
  (RelayDigit.encoding (compile h)).row (RelayDigit.input w a)

theorem entered (w : Nat) (a : Digit) (l : 0<w) : source (work w) a=entry w a := by
  cases w <;> first | contradiction | rfl

theorem correct (h : Table) (w : Nat) (a : Digit) (l : 0<w) :
    Halts (Two.step (program h)) (stopped (program h)) (entry w a) ↔
      detector.eventually (row h w a) := by
  rw [← entered w a l]
  exact (simulation h).correct (view (RelayDigit.active (compile h) w a))

end Rule30.Two.RelayRadix
