import Rule30.PacketSupplyPeriod

/-!
After an intervention on the written target, the tail of the
program is intact. One can follow it for any number of steps.
-/
namespace Rule30.Diagonal.Packets.Supply

def resume (p : Program) (i : Nat) (x : Bool) : Nat → Bool
  | 0 => x
  | k+1 => result (resume p i x k) (p (i+k)).1 (p (i+k)).2

variable {v : Scans} {r : Row} {n i s m : Nat} {p : Program} {x b d : Bool}

theorem resume_eval (p : Program) (x : Bool) (i k : Nat) :
    resume p i (eval p x i) k = eval p x (i+k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [resume,ih,← Nat.add_assoc,eval]

theorem complement (e : ∀ j, i≤j → (p j).1=true) (x : Bool) (k : Nat) :
    resume p i (!x) k = !resume p i x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [resume,resume,ih,e _ (by omega)]
    cases resume p i x k <;> cases (p (i+k)).2 <;> rfl

structure Future (v : Scans) (s n : Nat) (p : Program) (i : Nat) (x : Bool) : Prop where
  input : At (v s) n p i x
  future : ∀ k, v (s+k) = powers (v s) k

theorem Future.reaches (h : Future v s n p i x) (k : Nat) :
    At (v (s+89*k)) (n+241*k) p (i+k) (resume p i x k) := by
  induction k with
  | zero => exact h.input
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc,
        resume]
    have f := ih.next
    rw [h.future,← Sweep.powers_add,← h.future,← Nat.add_assoc] at f
    exact f

theorem Future.trace (h : Future v s n p i x) (k : Nat) :
    let t := s+89*k
    let j := n+241*k
    v t j = (true,resume p i x k) ∧
    (v t (j+70)).1 = !(p (i+k)).1 ∧
    (v t (j+228)).2 = (p (i+k)).2 ∧
    v (t+83) (j+228) = (true,(p (i+k)).2) ∧
    (v (t+84) (j+228)).2 = resume p i x (k+1) := by
  have f := (h.reaches k).stage
  have a := f.pending.ready
  have b := f.write.here
  rw [h.future,← Sweep.powers_add,← h.future,← Nat.add_assoc] at a b
  dsimp only
  refine ⟨f.sites.1,f.sites.2.1,f.sites.2.2.1,a,?_⟩
  rw [b,raised_bit,resume]

private theorem advance {q : Digit}
    (h : Linked (v s) m q (feed (material p i)))
    (e : ∀ k, v (s+k) = powers (v s) k) :
    Future v (s+5) (m+13) p i q.2 := by
  have g := h.transfer
  rw [route_action] at g
  constructor
  · rw [e];exact ⟨g.1,g.2⟩
  · intro k
    rw [Nat.add_assoc,e,e,Sweep.powers_add]

theorem replace (g : Blank r) (h : Stage (pairAt r s) n x b d (material p i)) (z : Bool) :
    let m := n+228
    let a := s+84
    let q := ((raised x b d).1,z)
    Sweep.plant r a m q = Forward.put (run r (a+m)) (↑a-↑m) z ∧
    Future (Sweep.branch r a m q) (s+89) (n+241) p i z := by
  dsimp only
  have f := Stage.post g h
  exact ⟨overwrite z f.here,advance
    (Linked.patch g f ((raised x b d).1,z)) (Sweep.continuous g _ _ _)⟩

end Rule30.Diagonal.Packets.Supply
