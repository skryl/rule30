import Rule30.DoubleRelayDigitTape

/-!
Each continuing instruction of the arithmetic loop takes one
through 390 ticks. The fixed 137-cell detector is silent during
every intermediate tick and rules out false positives forever
in the nonaccepting loop.
-/
namespace Rule30.Two.RelayDigit
open Feedback.Five (Device detector)

variable {p : Table} {j : Job} {q : Label} {d t : Nat} {x z : Row}
  {s : Config PC} {xs : Line}

inductive View (p : Table) : Config PC → Row → Prop where
  | point {x j q d t s xs} (a : Ready p j q d x) (c : Chain p j q t s xs) :
      View p s (run (board j d x) t)
  | sink {z} (u : ¬detector.eventually z) : View p ⟨.sink,0,0⟩ z

theorem view (a : Ready p j q d x) : View p (j.source q) (board j d x) :=
  .point a (table p j q)

theorem terminal (a : Ready p j q d x) (h : j.done=true) (t : Nat) :
    detector.fires (run (board j d x) t) ↔ t=13*extent j d+4 ∧ p.accept q=true := by
  rw [a.pulse,train,dif_pos h,Device.apply_map,result,identify]
  cases p.accept q <;> simp

private theorem final (a : View p s z) (h : stopped (program p) s) : detector.eventually z := by
  cases a with
  | sink => contradiction
  | @point x j q d t s xs a c =>
    have only (k : PC) (e : program p k=.halt) : k=.stop := by
      cases k <;> simp [program] at e ⊢
    cases c with
    | last e =>
      change program p (endPC p q)=.halt at h
      have b : p.accept q=true := by unfold endPC at h;split at h <;> first | assumption | contradiction
      refine ⟨13*extent j d+3,?_⟩
      rw [← run_add,terminal a e]
      exact ⟨by omega,b⟩
    | next _ _ u | move _ _ u => exact False.elim (u (only _ h))

theorem View.step (v : View p s z) (h : ¬stopped (program p) s) :
    ∃ n : Nat, 0<n ∧ n≤390 ∧ View p (Two.step (program p) s) (run z n) ∧
      ∀ i<n, ¬detector.fires (run z i) := by
  cases v with
  | sink u =>
    refine ⟨1,by decide,by decide,.sink ?_,fun _ _ f => u ⟨_,f⟩⟩
    rintro ⟨t,e⟩;rw [← run_add] at e;exact u ⟨_,e⟩
  | @point x j q d t s xs a c =>
    have limit : j.duration≤390 := by unfold Job.duration;split <;> decide
    cases c with
    | last e =>
      unfold finish endPC at h ⊢
      split at h
      · exact False.elim (h rfl)
      rename_i g
      rw [if_neg g]
      have never : ¬detector.eventually (board j d x) := by
        rintro ⟨t,r⟩;rw [terminal a e] at r;exact g r.2
      refine ⟨1,by decide,by decide,.sink ?_,?_⟩
      · rintro ⟨t,o⟩;rw [← run_add,← run_add] at o;exact never ⟨_,o⟩
      intro i _ o;rw [← run_add] at o;exact never ⟨_,o⟩
    | @next i s active l _ e =>
      refine ⟨j.duration-t,by omega,by omega,?_,?_⟩
      · rw [e,← run_add,show t+(j.duration-t)=j.duration by omega,shift p active]
        exact view (a.next active)
      intro r hr;rw [← run_add];exact a.early (by omega)
    | @move i s u r xs lt l _ e more =>
      refine ⟨u-t,by omega,by omega,?_,?_⟩
      · rw [e,← run_add,show t+(u-t)=u by omega];exact .point a more
      intro k hk;rw [← run_add];exact a.early (by omega)

def simulation (p : Table) : Realizes (program p) detector where
  Rel := View p
  finish := final
  advance v h := by
    obtain ⟨t,l,_,a,u⟩ := View.step v h
    exact ⟨t,l,a,u⟩

theorem initialized (g : (train p j).Clear d) (q : Label) :
    Ready p j q d ((train p j).seed d (index q)) := ⟨Device.start _ _ _,g⟩

theorem correctAt (g : (train p j).Clear d) (q : Label) :
    Halts (Two.step (program p)) (stopped (program p)) (j.source q) ↔
      detector.eventually ((train p j).placed d (index q)) := by
  rw [Device.placed,span]
  exact (simulation p).correct (view (initialized g q))

def launch (p : Table) (w : Nat) (q : Label) := (train p (.load 0 w)).board (index q)

theorem correct (p : Table) (w : Nat) (q : Label) :
    Halts (Two.step (program p)) (stopped (program p)) (entry w q) ↔
      detector.eventually (launch p w q) :=
  correctAt (Device.guarded (train p (.load 0 w))) q

end Rule30.Two.RelayDigit
