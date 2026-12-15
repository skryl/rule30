import Rule30.TwoQuickTape

/-!
The mode is physically stationary. In the first two transfers it is
stored twice. The first unspent slot determines the X test. The Y
test also uses the second command bit and the stored mode.
-/
namespace Rule30.Two.Quick
open Rule30.Quick.Islands

structure Forward (r : Row) (w : Stock) (n : Nat) (v : Bool) : Prop where
  fit : gain v n≤w.total v
  ready : Ready (send w n) v r

structure Back (r : Row) (w : Stock) (m e : Nat) (v : Bool) : Prop where
  base : m≤w.base
  bonus : e≤w.bonus
  ready : Ready (ret w m e) v r

variable {r : Row} {w : Stock} {n m e : Nat} {v : Bool}

theorem Forward.test (a : Forward r w n v) :
    r 7=v ∧ r 9=v ∧ run r 11 0=decide (n=0) := by
  have h := a.ready
  refine ⟨h.read.1,h.read.2,?_⟩
  cases n <;> rw [send,plain] at h <;> exact h.op.1

theorem Forward.next (a : Forward r w (n+1) v) :
    Silent r 480 ∧ Forward (run r 480) w n v := by
  obtain ⟨f,g⟩ := a
  rw [send,plain] at g
  rw [gain_succ] at f
  exact ⟨g.pair.1,by omega,g.pair.2⟩

theorem Forward.cross (a : Forward r w 0 v) :
    Silent r 240 ∧ Back (run r 240) w w.base w.bonus v := by
  have h := a.ready
  rw [send,plain] at h
  exact ⟨h.wait.1,Nat.le_refl _,Nat.le_refl _,h.wait.2⟩

def testY (r : Row) := run r 11 0 || (run r 251 0 && r 7)

theorem Back.test (a : Back r w m e v) :
    r 7=v ∧ r 9=v ∧ testY r=decide (amount v m e=0) := by
  have h := a.ready
  refine ⟨h.read.1,h.read.2,?_⟩
  rw [testY,h.read.1,show 251=240+11 by decide,run_add]
  cases m with
  | succ m =>
    rw [ret,plain] at h
    rw [h.op.1,h.write.2.op.1]
    simp [turn,toggle,amount]
  | zero =>
    cases e with
    | zero =>
      rw [ret,plain,loans] at h
      rw [h.op.1]
      cases v <;> rfl
    | succ e =>
      rw [ret,plain,loans] at h
      rw [h.op.1,h.write.2.op.1]
      cases v <;> rfl

theorem Back.fit (a : Back r w m e v) : amount v m e≤w.total v := by
  have f := a.base
  have g := a.bonus
  cases v <;> simp [amount,Stock.total] <;> omega

theorem Back.next (a : Back r w m e v) (p : amount v m e≠0) :
    ∃ t i j, (t=480 ∨ t=720) ∧ Silent r t ∧ Back (run r t) w i j v ∧
      amount v m e=amount v i j+1 := by
  obtain ⟨f,g,q⟩ := a
  cases m with
  | succ m =>
    rw [ret,plain] at q
    exact ⟨480,m,e,.inl rfl,q.pair.1,⟨by omega,g,q.pair.2⟩,by unfold amount;omega⟩
  | zero =>
    cases v with
    | true => contradiction
    | false =>
      cases e with
      | zero => contradiction
      | succ e =>
        rw [ret,plain,loans] at q
        exact ⟨720,0,e,.inr rfl,q.triple.1,⟨f,by omega,q.triple.2⟩,by simp [amount]⟩

/-- On the slow branch, the unused bonus fields leave the parity
zero at entry to the final common countdown. On the fast branch,
each extra unit is counted down by an actual source instruction. -/
theorem Back.launch (a : Back r w m e v) (p : amount v m e=0) :
    ∃ t, 0<t ∧ Silent r t ∧ Ready (countdown (w.total v)) false (run r t) := by
  have : m=0 := by unfold amount at p;omega
  subst m
  have h := a.ready
  rw [ret,plain] at h
  cases v with
  | false =>
    have : e=0 := by simpa [amount] using p
    subst e
    rw [loans] at h
    rw [show w.total false=w.bonus+w.base by simp [Stock.total,amount,Nat.add_comm]]
    exact ⟨240,by decide,h.wait⟩
  | true =>
    obtain ⟨s,f⟩ := h.loans
    obtain ⟨i,g⟩ := f.wait
    obtain ⟨j,k⟩ := Ready.final (m:=w.bonus) (n:=w.base) g
    rw [odd,decide_eq_true w.odd,← run_add,← run_add,← Nat.add_assoc] at k
    rw [show w.total true=w.base by simp [Stock.total,amount]]
    refine ⟨720*e+240+240*w.bonus,by omega,?_,k⟩
    apply (s.add i).add
    rwa [run_add]

end Rule30.Two.Quick
