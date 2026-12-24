import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareSample

/-! Read site four at phases 2, 3 and 4 of every eight ticks.
The first nonwaiting triple decides the answer. The reader simply
holds the third bit from then on. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare

def valid (t : Bool × Bool × Bool) := t.1 || !t.2.1

def latch (x : Row) : Nat → Option Bool
  | 0 => none
  | k+1 =>
    match latch x k with
    | some b => some b
    | none => let t := sample x k; if valid t then some t.2.2 else none

def on (x : Row) := ∃k,latch x k=some true

theorem fresh (a b : Nat) (s d : Bool) (v : Word) :
    let k := visit a b
    let x := input a b s d v
    (∀j,j<k → valid (sample x j)=false) ∧ valid (sample x k)=true ∧
      Rule30.run x (8*k+4) 4=answer a b s := by
  dsimp only
  refine ⟨?_,?_,congrArg (fun u => u.2.2) (arrived a b s d v)⟩
  · intro j l
    rw [waiting _ _ _ _ _ _ l]
    rfl
  rw [arrived,valid]
  simp <;> omega

theorem waitingLatch (a b : Nat) (s d : Bool) (v : Word) {k : Nat}
    (l : k≤visit a b) : latch (input a b s d v) k=none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [latch,ih (by omega),waiting _ _ _ _ _ _ l]
    rfl

theorem done (a b : Nat) (s d : Bool) (v : Word) {k : Nat}
    (l : visit a b<k) :
    latch (input a b s d v) k=some (answer a b s) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [latch]
    by_cases q : visit a b<k
    · rw [ih q]
    rw [show k=visit a b by omega,waitingLatch _ _ _ _ _ (Nat.le_refl _)]
    have h := (fresh a b s d v).2.1
    rw [arrived] at h
    simp only [arrived,h,if_true]

theorem exactLatch (a b : Nat) (s d : Bool) (v : Word) :
    on (input a b s d v) ↔ (if s then a<b else a=b) := by
  constructor
  · rintro ⟨k,h⟩
    by_cases l : k≤visit a b
    · rw [waitingLatch _ _ _ _ _ l] at h
      contradiction
    rw [done _ _ _ _ _ (by omega)] at h
    cases s <;> simpa [answer] using h
  intro h
  refine ⟨visit a b+1,?_⟩
  rw [done _ _ _ _ _ (Nat.lt_succ_self _)]
  cases s <;> simpa [answer] using h

end Rule30.WriteChain.Strip.Head.Train.Compare
