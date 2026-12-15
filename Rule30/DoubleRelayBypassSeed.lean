import Rule30.DoubleRelayBypass

/-!
The selector can be an ordinary time-zero input. Prepare one common
row up to the first shared test, then put the side into a single site.
Both starting rows simulate the two-counter program with no subsequent
changes. The opening relation verifies every instruction during the
first 1,036 ticks as well as all later instructions.
-/
namespace Rule30.Two.RelayBypass.Seed
open RelayBits (Stage gap slots parity result change Prefix)
open RelayRuler (Ready extent padding rowAt)
open Choice (center board)
open Choice.Index (tag)
open Feedback.Wall
open RelayScale (flip flip_resume)

variable {w t b n : Nat} {r z : Row} {e g m : Bool} {a : Stage} {q : Config PC} {xs : ListStep}

def row (w : Nat) (e : Bool) := switched 0 w false e

inductive Full : Config PC → Row → Prop where
  | ordinary {s z} (v : View s z) : Full s z
  | opening {s z a b g t xs} (nonempty : a.empty=false) (l : 4≤t)
      (c : Chain a b g t s xs)
      (next : View (source a.next (advance a b) (a.pick g)) (run z 1036))
      (safe : ∀ i<1036, ¬detector.fires (run z i)) :
      Full s (run z (t-4))

private theorem active (v : a.empty=false) (c : Chain a m g t q xs) :
    ¬stopped program q := by
  have p (j : PC) (h : program j=.halt) : j=.stop := by
    cases j <;> simp [program,inc,dec] at h ⊢ <;> split at h <;> contradiction
  intro h
  cases c with
  | last e => exact Bool.noConfusion (v.symm.trans e)
  | next _ _ u | move _ _ u => exact u (p _ h)

theorem Full.step (v : Full q z) (h : ¬stopped program q) :
    ∃ t : Nat, 0<t ∧ t≤1040 ∧ Full (Two.step program q) (run z t) ∧
      ∀ i<t, ¬detector.fires (run z i) := by
  cases v with
  | ordinary v =>
    obtain ⟨t,l,u,p,k⟩ := v.step h
    exact ⟨t,l,u,.ordinary p,k⟩
  | @opening z a b g t xs e l c q f =>
    cases c with
    | last j => exact False.elim (Bool.noConfusion (e.symm.trans j))
    | @next i s _ lt _ p =>
      refine ⟨1040-t,by omega,by omega,?_,?_⟩
      · rw [p,← run_add,show t-4+(1040-t)=1036 by omega]
        exact .ordinary q
      intro j hj;rw [← run_add];exact f _ (by omega)
    | @move i s j u ys lt ub _ p more =>
      refine ⟨j-t,by omega,by omega,?_,?_⟩
      · rw [p,← run_add,show t-4+(j-t)=j-4 by omega]
        exact .opening e (by omega) more q f
      intro k hk;rw [← run_add];exact f _ (by omega)

def simulation : Realizes program detector where
  Rel := Full
  finish v h := by
    cases v with
    | ordinary v => exact RelayBypass.simulation.finish v h
    | opening e _ c => exact False.elim (active e c h)
  advance v h := by
    obtain ⟨t,l,_,q,u⟩ := Full.step v h
    exact ⟨t,l,q,u⟩

private theorem member {j : Nat} {p : Config PC}
    (c : Chain a m g t q xs) (l : find j xs=some p) : ∃ ys, Chain a m g j p ys := by
  induction c with
  | move _ _ _ _ more ih =>
    rw [find] at l
    split at l
    · rename_i e;subst j
      have u := Option.some.inj l;subst p
      exact ⟨_,more⟩
    exact ih l
  | _ => contradiction

theorem sign (w : Nat) : result 0 w false=parity w := by
  rw [result,Stage.final,Stage.side,Stage.magnitude,show gap 0 w=w by simp [gap]]
  cases w <;> simp [RelayAlt.odd]

theorem input_bit (w : Nat) (e : Bool) (p : 0<w) :
    row w e (center (2*w) (padding 0 w)+72)=e := by
  have h := RelayRuler.start 0 w false (by simp [gap,p])
  rw [show gap 0 w=w by simp [gap]] at h
  have r := (h.check p e).2.1
  rw [sign,Bool.xor_self,Bool.false_xor] at r
  rw [row,switched,RelayRuler.fork,show gap 0 w=w by simp [gap]]
  exact r

private theorem resumed {d : Nat} (p : 0<w)
    (v : Ready r (n+1) w (Stage.entry w) false d) (e : Bool) :
    View (source (Stage.entry w).next (advance (Stage.entry w) false) ((Stage.entry w).pick e))
      (run (change (board r (n+1) d) (n+1) d e) 1036) := by
  have h := view (v.feedback e false)
  rw [transfer v.valid (by rw [← v.size];omega),Stage.entry_group _ p,initial,
      Bool.false_xor,Bool.xor_false] at h
  rw [show change (board r (n+1) d) (n+1) d e=flip r n d e from rfl,flip_resume]
  exact h

theorem initialized (w : Nat) (e : Bool) (p : 0<w) : Full (branch w e) (row w e) := by
  have h := RelayRuler.start 0 w false (by simp [gap,p])
  rw [show gap 0 w=w by simp [gap],sign] at h
  have j := (h.after p e).2
  have l : ∀ t<1036, ¬detector.fires (run (row w e) t) := by
    intro t k
    rw [row,switched,RelayRuler.fork,show gap 0 w=w by simp [gap],j]
    unfold Choice.time Choice.distance
    omega
  have u := entry_test w w p e
  rw [initial,checkpoint,Stage.entry_group _ p,initial,if_neg (by decide),if_neg (by simp)] at u
  obtain ⟨xs,c⟩ := member (table (Stage.entry w) false e) u
  have q : (Stage.entry w).empty=false := by
    apply Bool.eq_false_iff.mpr
    rw [Ne,Stage.empty_iff,Stage.entry_size _ p];omega
  have f : View (source (Stage.entry w).next (advance (Stage.entry w) false) ((Stage.entry w).pick e))
      (run (row w e) 1036) := by
    obtain ⟨r,a,k⟩ := h.ready p
    rw [Bool.xor_self] at a
    rw [row,switched,RelayRuler.fork,show gap 0 w=w by simp [gap],k]
    generalize eq : 2*w=i at a ⊢
    cases i with
    | zero => omega
    | succ i => exact resumed p a e
  exact Full.opening q (by decide) c f l

theorem correct (w : Nat) (e : Bool) (p : 0<w) :
    Halts (Two.step program) (stopped program) (branch w e) ↔ detector.eventually (row w e) :=
  simulation.correct (initialized w e p)

end Rule30.Two.RelayBypass.Seed
