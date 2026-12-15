import Rule30.DoubleRelayRulerTape

/-!
Make the physical selector equal to the program direction XOR
a phase correction. This correction vanishes for every comparison,
every shared branch and both terminal states.
-/
namespace Rule30.Two.RelayRuler
open RelayBits (Stage gap slots up parity upper span expand result PC program Chain
  finish ListStep inc dec table)
open Choice (board center distance)
open Feedback.Wall
open Feedback (input args args_input)

structure Ready (r : Row) (n d : Nat) (a : Stage) (g : Bool) (pad : Nat) : Prop where
  valid : Stage.Legal d a
  tape : RelayTrack.Ready mask r n (a.raw d) (g ^^ bias a) pad

variable {r z : Row} {n d pad t : Nat} {a : Stage} {g : Bool} {q : Config PC} {xs : ListStep}

theorem Ready.size (v : Ready r n d a g pad) : n=a.left :=
  v.tape.exactSize.trans (Stage.raw_size d a)

theorem switch (g p e : Bool) : (g ^^ p ^^ e)=(g ^^ e ^^ p) := by
  cases g <;> cases p <;> cases e <;> rfl

theorem Ready.feedback (v : Ready r (n+1) d a g pad) (e f : Bool) :
    Ready (Choice.returned r e f) n d a.next (a.pick (g ^^ e) ^^ f) pad := by
  have p : 0<a.left := by rw [← v.size];omega
  have h := v.tape.feedback e f
  rw [switch g _ e,picked v.valid _ p,switch _ _ f,Stage.raw_next v.valid p] at h
  exact ⟨v.valid.step p,h⟩

theorem Ready.next (v : Ready r (n+1) d a g pad) :
    Ready (Recurrent.frame r 80) n d a.next (a.pick g) pad := by
  simpa only [Choice.returned_false,Bool.xor_false] using v.feedback false false

theorem Ready.terminal (v : Ready r n d a g pad) (p : a.empty=true) (t : Nat) :
    detector.fires (run (board r n pad) t) ↔ t=13*pad+4 ∧ g=false := by
  have e : a.left=0 := (a.empty_iff).mp p
  have b : n=0 := v.size.trans e
  subst n
  rw [v.tape.terminal,last _ e,Bool.xor_false]

theorem Ready.safe (v : Ready r n d a g pad) (c : Chain a g t q xs) {i : Nat} (l : i<t) :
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
      have a0 : a.left≠0 := by intro b;have := a.empty_iff.mpr b;exact Bool.noConfusion (p.symm.trans this)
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

def encoding := RelayScale.pre (RelayTrack.encoding mask) expand
def install (x y : Nat) (g : Bool) := RelayTrack.install mask (up x y) (up y x) g
def extent (x y : Nat) := RelayTrack.extent mask (up x y) (up y x)
def padding (x y : Nat) := RelayTrack.padding mask (up x y) (up y x)

theorem launch (x y : Nat) (g : Bool) : encoding.row (input x y g)=install x y g := by
  rw [encoding,RelayScale.pre_row,expand,args_input]
  exact RelayTrack.launch mask _ _ _

theorem init (x y : Nat) (g : Bool) :
    simulation.Rel ((Stage.pair x y).source g) (encoding.row (input x y g)) := by
  rw [launch]
  have r : Ready (RelayTrack.seed mask (up x y) (up y x) g) (slots x y) (gap x y)
      (.pair x y) g (padding x y) := ⟨rfl,by rw [pair,Bool.xor_false];exact RelayTrack.compiled mask _ _ _⟩
  exact r.view

theorem correct (x y : Nat) (g : Bool) :
    Halts (Two.step program) (stopped program) ((Stage.pair x y).source g) ↔
      detector.eventually (encoding.row (input x y g)) := simulation.correct (init x y g)

theorem Ready.alarm (v : Ready r n d a g pad) (t : Nat) :
    detector.fires (run (board r n pad) t) ↔ t=Choice.time n pad ∧ a.final g=false := by
  induction n generalizing r a g t with
  | zero =>
    rw [v.tape.terminal,last _ v.size.symm,Bool.xor_false,Stage.terminal_bit _ _ v.size.symm];simp [Choice.time,Choice.distance]
  | succ n ih =>
    by_cases h : t<1040
    · exact iff_of_false (v.tape.early (by omega)) (by rw [Choice.later];omega)
    rw [show t=1040+(t-1040) by omega,run_add,Choice.turn,ih v.next,
      Stage.final_next _ _ (by rw [← v.size];omega),Choice.later]
    exact and_congr (by omega) Iff.rfl

theorem pulse (x y : Nat) (g : Bool) (t : Nat) :
    detector.fires (run (encoding.row (Feedback.input x y g)) t) ↔
      t=13*extent x y+4 ∧ result x y g=false := by
  have v : Ready (RelayTrack.seed mask (up x y) (up y x) g) (slots x y) (gap x y)
      (.pair x y) g (padding x y) := ⟨rfl,by rw [pair,Bool.xor_false];exact RelayTrack.compiled _ _ _ _⟩
  rw [launch];exact v.alarm t

end Rule30.Two.RelayRuler
