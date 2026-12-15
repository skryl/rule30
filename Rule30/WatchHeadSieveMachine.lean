import Rule30.WatchHeadSievePass

/-! A deterministic test of the evolving upper word. Its promise
concerns only the first round outside the two return cases.
If every round returns, no terminal promise is needed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve

def complete (z : Nat) : Prop :=
  ∀ n, prior z n → continues (iterateSource advance z n)=false →
    ∃ d≤32, armed (landing z n) d=true

def stop (z : Nat) := continues z=false ∧ (expose z).testBit 32=false
def move (z : Nat) := if continues z then advance z else z

theorem complete.next {z : Nat} (a : complete z) (b : continues z=true) :
    complete (advance z) := by
  intro n h g
  apply a (n+1) _ g
  intro j l
  cases j
  · exact b
  exact h _ (by omega)

theorem complete.before {z n d : Nat} (h : prior z n)
    (v : continues (iterateSource advance z n)=false)
    (l : d≤32) (p : armed (landing z n) d=true) : complete z := by
  intro i q r
  obtain w|w|w := Nat.lt_trichotomy i n
  · exact False.elim (Bool.false_ne_true (r.symm.trans (h _ w)))
  · subst i;exact ⟨d,l,p⟩
  exact False.elim (Bool.false_ne_true (v.symm.trans (q _ w)))

private theorem terminal {z : Nat} (a : allowed z) (h : complete z) (q : continues z=false) :
    guarded.eventually (station z) ↔ (expose z).testBit 32=false := by
  have u : prior z 0 := fun _ l => by omega
  obtain ⟨_,_,p⟩ := h 0 u q
  rw [delivery a u p,(exposed a u).1]
  exact Iff.rfl

private theorem sink {x : Row} (e : ¬guarded.eventually x) :
    ¬guarded.eventually (run x 1) ∧ ∀ j<1, ¬guarded.fires (run x j) := by
  refine ⟨?_,fun _ _ f => e ⟨_,f⟩⟩
  rintro ⟨j,p⟩
  exact e ⟨1+j,by rw [run_add];exact p⟩

def controller : Simulation move stop guarded where
  Rel z r := (allowed z ∧ complete z ∧ r=station z) ∨
    (continues z=false ∧ ¬stop z ∧ ¬guarded.eventually r)
  finish := by
    rintro z r (⟨a,h,rfl⟩|⟨_,g,_⟩) d
    · exact (terminal a h d.1).mpr d.2
    exact False.elim (g d)
  advance := by
    rintro z r (⟨a,h,rfl⟩|⟨q,_,e⟩) d
    · cases b : continues z with
      | true =>
        obtain ⟨v,f,g,_⟩ := round a b
        rw [move,if_pos b]
        exact ⟨20,by decide,.inl ⟨v,h.next b,f⟩,g⟩
      | false =>
        have e : ¬guarded.eventually (station z) := fun g => d ⟨b,(terminal a h b).mp g⟩
        rw [move,if_neg (by rw [b];decide)]
        exact ⟨1,by decide,.inr ⟨b,d,(sink e).1⟩,(sink e).2⟩
    rw [move,if_neg (by rw [q];decide)]
    exact ⟨1,by decide,.inr ⟨q,d,(sink e).1⟩,(sink e).2⟩

theorem exactController {z : Nat} (a : allowed z) (h : complete z) :
    guarded.eventually (station z) ↔ Halts move stop z :=
  (controller.correct (show controller.Rel z (station z) from .inl ⟨a,h,rfl⟩)).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
