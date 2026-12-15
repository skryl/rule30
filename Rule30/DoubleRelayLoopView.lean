import Rule30.DoubleRelayLoopProgram

/-!
Instruction simulation and stationary detector. The complete table,
including the repeated branch and relief steps, has a uniform upper
bound of 1040 ticks per instruction.
-/
namespace Rule30.Two.Loop
open Choice (board center distance)
open Feedback.Wall
open Feedback (input args args_input)

variable {r z : Row} {n d pad t : Nat} {a : Stage} {g : Bool} {q : Config PC} {xs : ListStep}

theorem Chain.limit (c : Chain a g t q xs) : t≤525 ∧ (a.done=true → t≤8) := by
  induction c with
  | last => exact ⟨by decide,fun _ => Nat.le_refl _⟩
  | next h l => exact ⟨l,fun e => False.elim (Bool.noConfusion (h.symm.trans e))⟩
  | move lt _ _ _ _ ih => exact ⟨by omega,fun h => Nat.le_trans (Nat.le_of_lt lt) (ih.2 h)⟩

theorem Ready.terminal (v : Ready r n d a g pad) (p : a.done=true) (t : Nat) :
    detector.fires (run (board r n pad) t) ↔ t=13*pad+4 ∧ g=false := by
  have e : a.left=0 := (a.done_iff).mp p
  have b : n=0 := v.size.trans e
  rw [v.tape.alarm,(a.raw d).empty _ ((Stage.raw_size _ _).trans e),b]
  simp [Choice.time,distance]

theorem Ready.safe (v : Ready r n d a g pad) (c : Chain a g t q xs) {i : Nat} (l : i<t) :
    ¬detector.fires (run (board r n pad) i) := by
  have h := c.limit
  by_cases p : a.done=true
  · rw [v.terminal p]
    have u := h.2 p
    have := v.tape.space.long
    omega
  have e := v.size
  have u := mt (a.done_iff).mpr p
  exact v.tape.early (by omega)

inductive View : Config PC → Row → Prop where
  | point {r n d a g pad t q xs} (v : Ready r n d a g pad) (c : Chain a g t q xs) :
      View q (run (board r n pad) t)
  | sink {z} (u : ¬detector.eventually z) : View (finish true) z

theorem Ready.view (v : Ready r n d a g pad) : View (a.source g) (board r n pad) :=
  View.point v (table a g)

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
      have a0 : a.left≠0 := by intro b;have := a.done_iff.mpr b;exact Bool.noConfusion (p.symm.trans this)
      have b := w.size
      cases n with
      | zero => omega
      | succ n =>
        refine ⟨1040-t,by omega,by omega,?_,?_⟩
        · rw [e,← run_add,show t+(1040-t)=1040 by omega,Choice.turn]
          exact w.next.view
        intro j hj;rw [← run_add];exact w.tape.early (by omega)
    | @move i s j u ys lt l _ e more =>
      refine ⟨j-t,by omega,by omega,?_,?_⟩
      · rw [e,← run_add,show t+(j-t)=j by omega]
        exact .point w more
      intro k hk;rw [← run_add];exact w.safe more (by omega)

def simulation : Realizes program detector where
  Rel := View
  finish := final
  advance v h := by
    obtain ⟨t,l,_,w,u⟩ := v.step h
    exact ⟨t,l,w,u⟩

def expand (w : List Bool) :=
  let (x,y,g) := args w
  input (up x y) (up y x) g

def encoding := RelayScale.pre Ferry.encoding expand
def install (x y : Nat) (g : Bool) := Ferry.install (up x y) (up y x) g
def extent (x y : Nat) := Ferry.extent (up x y) (up y x)
def padding (x y : Nat) := Ferry.padding (up x y) (up y x)
def slots (x y : Nat) := max (up x y) (up y x)

theorem launch (x y : Nat) (g : Bool) : encoding.row (input x y g)=install x y g := by
  rw [encoding,RelayScale.pre_row,expand,args_input]
  exact Ferry.launch _ _ _

theorem init (x y : Nat) (g : Bool) :
    simulation.Rel ((Stage.pair x y).source g) (encoding.row (input x y g)) := by
  rw [launch]
  have r : Ready (Ferry.seed (up x y) (up y x) g) (slots x y) (gap x y)
      (.pair x y) g (padding x y) := ⟨rfl,Ferry.compiled _ _ _⟩
  exact r.view

theorem correct (x y : Nat) (g : Bool) :
    Halts (Two.step program) (stopped program) ((Stage.pair x y).source g) ↔
      detector.eventually (encoding.row (input x y g)) := simulation.correct (init x y g)

theorem order (x y : Nat) : up x y<up y x ↔ x<y := by
  have b : base 0=0 := rfl
  unfold up
  by_cases p : x≤y
  · rw [show x-y=0 by omega,b]
    by_cases h : x=y
    · subst y;rw [Nat.sub_self,b];omega
    omega
  rw [show y-x=0 by omega,b];omega

theorem pulse (x y : Nat) (g : Bool) (t : Nat) :
    detector.fires (run (encoding.row (input x y g)) t) ↔
      t=13*extent x y+4 ∧ (x<y ∨ x=y ∧ g=decide (x%2=1)) := by
  rw [encoding,RelayScale.pre_row,expand,args_input]
  dsimp only
  rw [Ferry.pulse,order]
  apply and_congr Iff.rfl
  by_cases h : x=y
  · subst y;rw [up,Nat.sub_self,show base 0=0 by rfl,Nat.add_zero]
  have p := order x y
  have u := order y x
  have e : up x y≠up y x := by omega
  simp [e,h]

theorem classification (x y : Nat) (g : Bool) :
    Halts (Two.step program) (stopped program) ((Stage.pair x y).source g) ↔
      x<y ∨ x=y ∧ g=decide (x%2=1) := by
  simp only [correct,Detector.eventually,pulse,exists_eq_left]

end Rule30.Two.Loop
