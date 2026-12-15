import Rule30.QuickStopCadenceSwitch

/-! A one-cell input switch can start a permanent loop or
increase its occupancy. The steady value of site 27 distinguishes
the two occupancies at every subsequent selected contact. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence

open Triplet (Cfg Word before)

def atFour : Nat → Fin 28
  | 18 => 16
  | 19 => 26
  | 22 => 7
  | 23 => 16
  | 24 => 24
  | 25 => 5
  | 26 => 22
  | 27 => 22
  | 28 => 23
  | 29 => 7
  | 30 => 8
  | 31 => 8
  | _ => 0

theorem fourSteps (a b c d : Bool) :
    Rel 4 (start [a,b,c,d]) (encoding.row [a,b,c,d]) := by
  rw [encoded _ (by simp),row]
  apply sound (i:=atFour (number [a,b,c,d]))
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem strip {n : Nat} {x : Row} {c : Cfg}
    (r : Rel n c x) (h : before c n) :
    Rel 0 (iterateSource CTS.next c n) (run x (22*n)) := by
  induction n generalizing c x with
  | zero => exact r
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (22*n),run_add]
    exact ih (r.drop (h 0 (by omega))) (fun j e => h (j+1) (by omega))

theorem advanceState (c : Cfg) (k : Nat) :
    iterateSource CTS.next c (k+1)=CTS.next (iterateSource CTS.next c k) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih (CTS.next c)

variable {a b c d : Bool}

theorem recurring (h : b=true ∨ d=true) (a c : Bool) (k : Nat) :
    stateAt [a,b,c,d] (4+k)=cyclicState (decide (k%2=1)) (b && d) := by
  induction k with
  | zero =>
    cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | simp at h
  | succ k ih =>
    have u : stateAt [a,b,c,d] (4+(k+1))=CTS.next (stateAt [a,b,c,d] (4+k)) :=
      advanceState _ _
    rw [u,ih,(transition _ _).1]
    by_cases p : k%2=1
    · rw [decide_eq_true p,decide_eq_false (by omega : ¬(k+1)%2=1)]
      rfl
    rw [decide_eq_false p,decide_eq_true (by omega : (k+1)%2=1)]
    rfl

theorem never (h : b=true ∨ d=true) (a c : Bool) :
    ¬Halts CTS.next CTS.halted (start [a,b,c,d]) := by
  rintro ⟨k,f⟩
  by_cases g : k<4
  · exact fourth a b c d _ g f
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt g)
  change CTS.halted (stateAt _ _) at f
  rw [recurring h] at f
  exact (transition _ _).2.2.2 f

private theorem baseMore {x : Row} {v : Cfg}
    (r : Rel 0 v x) (g : ¬CTS.halted v) :
    v.tape=codeword (phase v) (more (port v x)) := by
  have m := r.reconstruct
  rw [read,if_neg (mt r.empty.mp g),pace r.warm] at m
  exact m.symm

theorem retain (h : b=true ∨ d=true) (a c : Bool) (k : Nat) :
    let y := contact [a,b,c,d] (4+k)
    y 27=(b && d) ∧ head y=decide (k%2=1) ∧ append y=decide (k%2=1) ∧
    tape y=codeword (decide (k%2=1)) (b && d) := by
  let w := [a,b,c,d]
  have p (j : Nat) : before (start w) j := fun i _ e => never h a c ⟨i,e⟩
  have z : Rel 0 (stateAt w (4+k)) (run (encoding.row w) (22*(4+k))) := by
    rw [Nat.mul_add,run_add]
    have v := strip (fourSteps a b c d) (fourth a b c d)
    rw [Nat.add_comm 4 k]
    exact v.visit (k:=k) (fun j _ e => never h a c ⟨j+4,e⟩)
  have g := baseMore z (p (4+k+1) _ (Nat.lt_succ_self _))
  have l : w.length≤5 := by simp [w]
  rw [←(locate l (p (4+k))).1] at g
  have m := inspect l (p (4+k))
  have u := progress (j:=4+k) l (p _)
  have eq := recurring h a c k
  change stateAt w (4+k)=_ at eq
  rw [eq] at g m u
  dsimp only
  refine ⟨?_,u.1.trans (transition _ _).2.1,?_,m.1⟩
  · rw [(transition _ _).2.2.1] at g
    have q (v j i : Bool) (e : codeword v j=codeword v i) : i=j := by
      cases v <;> cases j <;> cases i <;> first | rfl | contradiction
    exact q _ _ _ g
  rw [u.2.1]
  cases decide (k%2=1) <;> cases (b && d) <;> rfl

end Rule30.Quick.Stop.Free.Port.Cadence
