import Rule30.WatchQueue

/-!
The two actual cells at the first decoder choose the repeatedly
rewritten lane and the exit. The other operand survives the
negative branch and becomes the next accumulator value.
-/
namespace Rule30.Watched.Control.Store.Banks

theorem ports (a b : Bool) (w n : Nat) (cs : List Nat) :
    let s := start a b n cs w
    run s 5600 2=(a ^^ b) ∧ run s 5600 10=(!a) := by
  obtain ⟨h,k⟩ := Replay.Dual.prepare a b (switch++waitFor n cs) w
  dsimp only [start,begin]
  rw [k.eq]
  exact h.bits _

theorem during (a b : Bool) (w n j : Nat) (cs : List Nat) (e : j<n) :
    let s := start a b n cs w
    let q := run s 5600 2
    let m := run s 5600 10
    run s (6000+8*j) 5=m ∧
    showLanes (run s (6000+8*j+1)) m (!q) ∧
    showLanes (run s (6000+8*j+5)) m q := by
  obtain ⟨p,r⟩ := ports a b w n cs
  have t : waitFor n cs=hold (2*j+2) (waitFor (n-j-1) cs) := by
    have d (u v : Nat) (ps : List Nat) : hold (u+v) ps=hold u (hold v ps) := by
      induction u with
      | zero => rw [Nat.zero_add];rfl
      | succ u ih => rw [Nat.succ_add,hold_succ,ih,hold_succ]
    unfold waitFor
    rw [show 2*n=(2*j+2)+2*(n-j-1) by omega,d]
  dsimp only
  rw [p,r,start,t]
  exact toggles _ _ _ _ _

theorem decide_slots (a b : Bool) (w n : Nat) (cs : List Nat) :
    let s := start a b n cs w
    if run s 5600 2 then First s (6000+8*n+26)
    else run s (6000+8*n+50) 2=run s 5600 10 ∧
      Gap s (6000+8*n+50) (input cs (leftOver a b n w)) := by
  dsimp only
  rw [(ports a b w n cs).1,(ports a b w n cs).2]
  have t := branch a b n cs w
  cases e : a ^^ b <;> rw [e] at t
  · obtain ⟨h,k⟩ := proceed a b n cs w e
    exact ⟨by rw [k.eq,stored _ h],k⟩
  exact t

end Rule30.Watched.Control.Store.Banks
