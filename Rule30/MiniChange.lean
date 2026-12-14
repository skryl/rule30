import Rule30.MiniPhysical

/-!
A post-write change at one site redirects all subsequent stages.
The default supply of 11 records keeps both trajectories distinct
forever.
-/
namespace Rule30.Diagonal.Packets.Mini

variable {v : Scans} {r : Row} {n s m : Nat} {xs : Records} {x b d : Bool}

private theorem continueAfter {q : Digit} (h : Sent (v s) m q (streamIn (cards xs)))
    (e : ∀ k, v (s+k) = powers (v s) k) :
    Trail v (s+5) (m+13) xs q.2 := by
  constructor
  · rw [e];exact ⟨h.transfer.1,h.transfer.2⟩
  · intro k;rw [Nat.add_assoc,e,e,Sweep.powers_add]

theorem replace (g : Blank r) (h : Live (pairAt r s) n x b d (cards xs)) (z : Bool) :
    let m := n+7
    let a := s+3
    let q := ((raised x b d).1,z)
    Sweep.plant r a m q = Forward.put (run r (a+m)) (↑a-↑m) z ∧
    Trail (Sweep.branch r a m q) (s+8) (n+20) xs z := by
  dsimp only
  have a : Sent (pairAt r (s+3)) (n+7) (raised x b d) (streamIn (cards xs)) := by
    rw [Sweep.orbit g];exact h.update
  exact ⟨overwrite z a.here,continueAfter
    (Sent.patch g a ((raised x b d).1,z)) (Sweep.continuous g _ _ _)⟩

def change (xs : Records) (x : Bool) (k : Nat) (z : Bool) :=
  Forward.put (run (row xs x) (28*k+10)) (-2-12*k-4) z

theorem changed (xs : Records) (x : Bool) (k : Nat) (z : Bool) (l : Nat) :
    let rest := xs.drop (k+1)
    Event (change xs x k z) (18+28*l) (-2-12*(↑k+1)-12*l)
      (eval rest z l) (current (rest.drop l)) (eval rest z (l+1)) := by
  have e := replace (blank xs x) (orbit xs x k).operation z
  dsimp only at e ⊢
  rw [drop_step]
  apply e.2.observe
  intro a b
  rw [Sweep.later _ _ _ _ _ _ (by omega),e.1,
      show 8*k+3+(2+20*k+7)=2+(28*k+10) by omega,
      show (↑(8*k+3:Nat):Int)-↑(2+20*k+7:Nat) = -2-12*k-4 by omega,
      run_add,← row,← change]
  rw [show 8*k+8+a+(2+20*k+20+b)-(2+(28*k+10)) = 18+a+b by omega,
      show (↑(8*k+8+a+(2+20*k+20+b):Nat):Int)-2*↑(2+20*k+20+b:Nat) =
        -2-12*(↑k+1)+a-b by omega]

theorem restart (xs : Records) (x : Bool) (k l : Nat) :
    eval (xs.drop k) (eval xs x k) l = eval xs x (k+l) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [eval,ih,List.drop_drop,← Nat.add_assoc,eval]

theorem invertible (h : Enabled xs) (x : Bool) (l : Nat) :
    eval xs (!x) l = !eval xs x l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have a : (current (xs.drop l)).1=true := by
      have g : Enabled (xs.drop l) := fun p hp => h p (List.mem_of_mem_drop hp)
      cases e : xs.drop l with
      | nil => rfl
      | cons p ys => rw [e] at g;exact g p (by simp)
    rw [eval,eval,ih,a]
    cases eval xs x l <;> cases (current (xs.drop l)).2 <;> rfl

theorem reversed (xs : Records) (x : Bool) (k l : Nat) (e : Enabled (xs.drop (k+1))) :
    Event (change xs x k (!(eval xs x (k+1)))) (18+28*l) (-2-12*(↑k+1)-12*l)
      (!(eval xs x (k+1+l))) (current (xs.drop (k+1+l))) (!(eval xs x (k+1+l+1))) := by
  have h := changed xs x k (!(eval xs x (k+1))) l
  dsimp only at h
  rw [invertible e,invertible e,restart,restart,← Nat.add_assoc,List.drop_drop] at h
  exact h

end Rule30.Diagonal.Packets.Mini
