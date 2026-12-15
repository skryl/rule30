import Rule30.DoubleRelayBypassProgram

/-!
The unchanged Ruler board runs the variable-rate arithmetic table.
Every transition takes at most 1,040 ticks, including the handoff
to single-unit Y and the odd-remainder exit back to pairs in X.
-/
namespace Rule30.Two.RelayBypass
open RelayBits (Stage gap slots up parity upper span result)
open RelayRuler (Ready mask encoding install extent padding launch)
open Choice (board center distance)
open Feedback.Wall
open Feedback (input)

variable {r z : Row} {n d pad t : Nat} {a : Stage} {b g : Bool} {q : Config PC} {xs : ListStep}

theorem Chain.limit (c : Chain a b g t q xs) : t≤527 ∧ (a.empty=true → t≤8) := by
  induction c with
  | last => exact ⟨by decide,fun _ => Nat.le_refl _⟩
  | next h l => exact ⟨l,fun e => False.elim (Bool.noConfusion (h.symm.trans e))⟩
  | move lt _ _ _ _ ih => exact ⟨by omega,fun h => Nat.le_trans (Nat.le_of_lt lt) (ih.2 h)⟩

theorem safe (v : Ready r n d a g pad) (c : Chain a (mode d a.magnitude) g t q xs) {i : Nat} (l : i<t) :
    ¬detector.fires (run (board r n pad) i) := by
  have h := c.limit
  by_cases p : a.empty=true
  · rw [v.terminal p]
    have u := h.2 p
    have := v.tape.space.long
    omega
  have e := v.size
  have u := mt (a.empty_iff).mpr p
  exact v.tape.early (by omega)

inductive View : Config PC → Row → Prop where
  | point {r n d a g pad t q xs} (v : Ready r n d a g pad) (c : Chain a (mode d a.magnitude) g t q xs) :
      View q (run (board r n pad) t)
  | sink {z} (u : ¬detector.eventually z) : View (finish true) z

theorem view (v : Ready r n d a g pad) : View (source a (mode d a.magnitude) g) (board r n pad) :=
  View.point v (table a _ g)

private theorem onlyStop (j : PC) (h : program j=.halt) : j=.stop := by
  cases j <;> simp [program,inc,dec] at h ⊢ <;> split at h <;> contradiction

private theorem final (v : View q z) (h : stopped program q) : detector.eventually z := by
  cases v with
  | sink => contradiction
  | @point r n d a g pad t q xs w c =>
    cases c with
    | last p =>
      cases g
      · have := w.tape.space.long
        refine ⟨13*pad+4-8,?_⟩
        rw [← run_add,w.terminal p];exact ⟨by omega,rfl⟩
      contradiction
    | next _ _ e | move _ _ e =>
      exact False.elim (e (onlyStop _ h))

theorem View.step (v : View q z) (h : ¬stopped program q) :
    ∃ t : Nat, 0<t ∧ t≤1040 ∧ View (Two.step program q) (run z t) ∧
      ∀ i<t, ¬detector.fires (run z i) := by
  cases v with
  | sink u =>
    refine ⟨1,by decide,by decide,View.sink ?_,fun _ _ f => u ⟨_,f⟩⟩
    rintro ⟨t,e⟩;rw [← run_add] at e;exact u ⟨_,e⟩
  | @point r n d a g pad t q xs w c =>
    cases c with
    | last p =>
      cases g
      · exact False.elim (h rfl)
      have never : ¬detector.eventually (board r n pad) := by
        rintro ⟨t,e⟩
        rw [w.terminal p] at e;exact Bool.noConfusion e.2
      refine ⟨1,by decide,by decide,View.sink ?_,?_⟩
      · rintro ⟨t,e⟩;rw [← run_add,← run_add] at e;exact never ⟨_,e⟩
      intro i _ e;rw [← run_add] at e;exact never ⟨_,e⟩
    | @next i s p l _ e =>
      have a0 : a.left≠0 := by intro b;have := a.empty_iff.mpr b;exact Bool.noConfusion (p.symm.trans this)
      have b := w.size
      cases n with
      | zero => omega
      | succ n =>
        refine ⟨1040-t,by omega,by omega,?_,?_⟩
        · rw [e,← run_add,show t+(1040-t)=1040 by omega,Choice.turn]
          rw [← transfer w.valid (by rw [← w.size];omega)]
          exact view w.next
        intro j hj;rw [← run_add];exact w.tape.early (by omega)
    | @move i s j u ys lt l _ e more =>
      refine ⟨j-t,by omega,by omega,?_,?_⟩
      · rw [e,← run_add,show t+(j-t)=j by omega]
        exact .point w more
      intro k hk;rw [← run_add];exact safe w more (by omega)

def simulation : Realizes program detector where
  Rel := View
  finish := final
  advance v h := by
    obtain ⟨t,l,_,w,u⟩ := v.step h
    exact ⟨t,l,w,u⟩

theorem init (x y : Nat) (g : Bool) :
    simulation.Rel (⟨.first g,x,y⟩) (encoding.row (input x y g)) := by
  rw [launch]
  have r : Ready (RelayTrack.seed mask (up x y) (up y x) g) (slots x y) (gap x y)
      (.pair x y) g (padding x y) := ⟨rfl,by rw [RelayRuler.pair,Bool.xor_false];exact RelayTrack.compiled mask _ _ _⟩
  exact view r

theorem correct (x y : Nat) (g : Bool) :
    Halts (Two.step program) (stopped program) (⟨.first g,x,y⟩) ↔
      detector.eventually (encoding.row (input x y g)) := simulation.correct (init x y g)

end Rule30.Two.RelayBypass
