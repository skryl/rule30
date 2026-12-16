import Rule30.QuickStopCadenceParityPins

/-! The waiting class supports an unbounded three-command cycle. Each contact recovers the tape within five ticks at the same physical columns. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Parity

variable {x : Row} {p : Phase} {c : Cfg}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 14000000 in
private theorem signals : ∀ j : Fin (state false).size,∀ i : Fin 2,∀ k : Phase,
    let z := (state false).get j.val + 34359738368*i.val
    visible (packed z (offset k)) (cycle k)=true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem recurring (h : Neutral x) (p : Phase) :
    visible (scan x (offset p)) (cycle p)=true := by
  obtain ⟨z,v,l⟩ := Upper.witness x 36
  obtain ⟨j,m⟩ := h.2
  change low x%2^35=(state false).get j.val at m
  rw [v.equal (by decide) (by decide)] at m
  have u := signals j ⟨z/34359738368,by omega⟩ p
  dsimp only at u
  rw [←m,show z%2^35+34359738368*(z/34359738368)=z by omega] at u
  exact sampled (c:=cycle p) ⟨h.primed.armed,h.primed.wait⟩ v u

theorem running (p : Phase) :
    ¬ CTS.halted (cycle p) ∧ CTS.next (cycle p)=cycle (rotate p) := by
  have ext {a b : Cfg} : a.phase=b.phase → a.tape=b.tape → a=b := by
    cases a;cases b;simp;exact And.intro
  have r : ∀ i : Phase, (cycle i).tape≠[] ∧
      (CTS.next (cycle i)).phase=(cycle (rotate i)).phase ∧
      (CTS.next (cycle i)).tape=(cycle (rotate i)).tape := by decide +kernel
  exact ⟨(r p).1,ext (r p).2.1 (r p).2.2⟩

def seen (c : Cfg) (x : Row) := visible (scan x (offset c.phase)) c=true

inductive Rel : Cfg → Row → Prop where
  | done {c x} : CTS.halted c → Triplet.Ready x → seen c x →
      hit (run x 11)=true → Rel c x
  | action {c x} : ¬CTS.halted c → Triplet.Ready x → seen c x →
      Rel (CTS.next c) (run x 11) → Rel c x
  | loop (p : Phase) {x : Row} : Neutral x → Rel (cycle p) x

theorem Rel.wait (r : Rel c x) : Triplet.Ready x := by
  cases r with
  | done _ q | action _ q => exact q
  | loop _ h => exact ⟨h.primed.armed,h.primed.wait⟩

theorem Rel.read (r : Rel c x) : seen c x := by
  cases r with
  | done _ _ h | action _ _ h => exact h
  | loop _ h => exact recurring h _

theorem Rel.step (r : Rel c x) (u : ¬CTS.halted c) : Rel (CTS.next c) (run x 11) := by
  cases r with
  | done h => contradiction
  | action _ _ _ q => exact q
  | loop p h =>
    rw [(running p).2]
    exact .loop _ (h.returned 1)

theorem Rel.stopped (r : Rel c x) (u : CTS.halted c) : hit (run x 11)=true := by
  cases r with
  | done _ _ _ h => exact h
  | action h => contradiction
  | loop p => exact False.elim ((running p).1 u)

end Rule30.Quick.Stop.Free.Port.Cadence.Parity
