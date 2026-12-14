import Rule30.Quad.CommandPairLoop

/-!
Direct causal tests for the separated gates. In each of the four
cases the earlier true result alone can be changed to zero, the
next operand at site 7 remains zero and the next output changes.
Restoring site 6 alone restores the later output.
-/
namespace Rule30.Quad.Command.Pair
open Fresh (assign)

variable {x : Row} {V : Program} {v : Motion.Tape} {p q : Bool} {i k : Nat}

theorem flag (h : Input x v p) (b : Bool) : Input (assign x 6 (!b)) v b := by
  apply make
  · intro j
    rw [assign,if_neg (by omega)]
    exact h.left j
  · simp [assign]
  intro j lo hi
  rw [assign,if_neg (by omega),show j=1+↑(j-1).toNat by omega,h.digits (by omega),
    if_neg (by omega)]

def channel (x : Row) (i k : Nat) (d : Bool) :=
  port (run (assign (run x (i*272+8)) 1 d) (k*272))

theorem arrived (h : Input x V.wire p) (w : Run (current V (i+1)) k) (b : Bool) :
    let u := channel x i k b
    Input u (controller .imply (current (current V (i+1)) k).rotate.wire) b ∧
    (b=false → u 7=false) := by
  let y := assign (run x (i*272+8)) 1 b
  have a : Read y (current V (i+1)).wire := (live h i).replace _
  have e : y 1=b := by simp [y,assign]
  have u := Route.stage a k
  rw [(current _ k).begin,w.2.1] at u
  have z := (connected a w).1.trans e
  have m := u.next
  rw [z] at m
  exact ⟨m,fun l => u.off (z.trans l)⟩

def Causal (x : Row) (i k : Nat) :=
  let launched := run x ((i+k+1)*272)
  let changed := channel x i k false
  result x i=true ∧ result x (i+k+1)=false ∧
  launched 6=false ∧ launched 7=false ∧
  changed 6=true ∧ changed 7=false ∧ run changed 8 1=true ∧
  run (assign changed 6 (launched 6)) 8 1=false

private theorem low (u v : Bool) :
    false=(!u || v) → u=true ∧ v=false := by
  cases u <;> cases v <;> decide

theorem causal (h : Input x V.wire p) (w : Run (current V (i+1)) k)
    (z : Step x i k) (off : result x (i+k+1)=false) : Causal x i k := by
  have e := z.2
  rw [off] at e
  have d := low _ _ e
  have a := (continuing h (i+k+1)).data
  rw [z.1.1,d.1,Bool.not_true] at a
  obtain ⟨m,n⟩ := arrived h w false
  have u := n rfl
  have v := (flag m true).run8.2
  rw [show assign _ 6 (!true) 7=channel x i k false 7 by
    simp [assign],u] at v
  have j := m.run8.2
  rw [u] at j
  unfold Causal
  dsimp only
  rw [a]
  exact ⟨d.1,off,rfl,d.2,m.data,u,j,v⟩

theorem witnesses (m : Mode) :
    Causal (row m true false) 18 13 ∧
    Causal (row m false false) 32 14 ∧
    Causal (row m false true) 47 14 ∧
    Causal (row m true true) 62 1 := by
  refine ⟨causal (ready _ _ _).1 routes.1 (operations (ready _ _ _).1).1 ?_,
    causal (ready _ _ _).1 routes.2.1 (operations (ready _ _ _).1).2.1 ?_,
    causal (ready _ _ _).1 routes.2.2.1 (operations (ready _ _ _).1).2.2.1 ?_,
    causal (ready _ _ _).1 routes.2.2.2 (operations (ready _ _ _).1).2.2.2 ?_⟩
  · exact (chain m true false).2.2.1.2.2
  · exact (chain m false false).2.2.2.1.2.2
  · exact (chain m false true).2.2.2.2.1.2.2
  · exact (chain m true true).2.2.2.2.2.1.2.2


def Sensitive (x : Row) (i k : Nat) :=
  enabled (run (run x (i*272+8)) (k*272))

theorem one (z : Step x i k) {j : Nat} (a : Step x (i+k+1) j) :
    Sensitive x i k ∨ Sensitive x (i+k+1) j := by
  by_cases e : result x i=true
  · exact Or.inl (z.1.2.1.mpr e)
  apply Or.inr
  apply a.1.2.1.mpr
  rw [z.2,Bool.eq_false_iff.mpr e]
  rfl

/-- At least two of the four transfers have an operand-sensitive
    receiver on every cycle, for any payload in the right register. -/
theorem lively (h : Input x P.wire true) (n : Nat) :
    let y := run x (n*19312+1088)
    (Sensitive y 18 13 ∨ Sensitive y 32 14) ∧
    (Sensitive y 47 14 ∨ Sensitive y 62 1) := by
  obtain ⟨a,b,c,d⟩ := (recurring h n).2.2.2.1
  rw [run_add]
  exact ⟨one a b,one c d⟩

end Rule30.Quad.Command.Pair
