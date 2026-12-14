import Rule30.WatchExit

/-!
Repeat the original four-tick operation, then switch to a supplied
continuation. All commands share the two-cell alarm. A match at any
intermediate iteration exits at the first offending pass.
-/
namespace Rule30.Watched.Control

def hold (m : Nat) (cs : List Nat) := List.replicate m 3 ++ cs

theorem hold_succ (m : Nat) (cs : List Nat) : hold (m+1) cs=3::hold m cs := by
  simp [hold,List.replicate_succ]

theorem hold_last (m : Nat) (cs : List Nat) : hold (m+1) cs=hold m (3::cs) := by
  simp [hold,List.replicate_succ']

theorem unfold_pass (cs : List Nat) (w : Nat) :
    Gap (input (3::cs) w) 4 (launch cs (pass w)) :=
  jump (3::cs) _ (by simp [Nat.testBit_shiftLeft])

theorem one_pass (cs : List Nat) {w : Nat} (h : mark w=false) :
    Gap (input (3::cs) w) 4 (input cs (next w)) := by
  have e : (next w <<< 1)=pass w := by
    apply Nat.eq_of_testBit_eq
    intro j
    cases j with
    | zero => rw [contact,h];simp [Nat.testBit_shiftLeft]
    | succ j =>
      simp [next,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
        show 1+j=j+1 by omega]
  change Gap _ _ (launch cs (next w <<< 1))
  rw [e]
  exact unfold_pass _ _

theorem loop (cs : List Nat) {w m : Nat} (h : live w m) :
    Gap (input (hold m cs) w) (4*m) (input cs (word w m)) := by
  induction m generalizing cs with
  | zero => exact Gap.refl _
  | succ m ih =>
    rw [hold_last,succ,Nat.mul_succ]
    exact (ih _ (before h (by omega))).trans (one_pass _ (h _ (by omega)))

theorem early (cs : List Nat) {w m : Nat} (h : live w m)
    (q : mark (word w m)=true) : First (input (hold (m+1) cs) w) (4*(m+1)) := by
  rw [hold_last,Nat.mul_succ]
  apply ((loop _ h).trans (unfold_pass _ _)).report
  rw [gate,contact,q]

def program (m : Nat) := hold m probe

/-- When the continuation is reached, exactly one new value at site
2 determines the first-hit time or permanent silence. -/
theorem release {w m : Nat} (h : live w m) :
    let s := input (program m) w
    run s (4*m) 2=(word w m).testBit 0 ∧
    (if (word w m).testBit 0 then First s (4*m+1) else ¬ alarm.eventually s) := by
  have p := loop probe h
  refine ⟨?_,?_⟩
  · change run (input (hold m probe) w) _ _=_
    rw [p.eq]
    exact operand _ _ 0
  cases a : (word w m).testBit 0
  · exact mt p.eventual.mp (skip a)
  exact p.completes (take a)

theorem decision {w m : Nat} (h : live w m) :
    alarm.eventually (input (program m) w) ↔ (word w m).testBit 0=true := by
  rw [program,(loop _ h).eventual]
  cases a : (word w m).testBit 0
  · simp [skip a]
  exact ⟨fun _ => rfl,fun _ => ⟨1,(take a).1⟩⟩

theorem parity {w : Nat} (h : Locked w) (n : Nat) :
    (word w (2*n)).testBit 0=w.testBit 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,succ]
    rw [((h.forever (2*n+1)).change.2),succ, (h.forever (2*n)).change.2,ih]
    simp

theorem alternates {w : Nat} (h : Locked w) (m : Nat) :
    alarm.eventually (input (program (m+1)) w) ↔
    ¬ alarm.eventually (input (program m) w) := by
  rw [decision (h.live _),decision (h.live _),succ,(h.forever _).change.2]
  simp

end Rule30.Watched.Control
