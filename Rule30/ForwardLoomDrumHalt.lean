import Rule30.ForwardLoomDrumSweep

/-! Count every discharge in the source queue. The two nonhalting
cases regenerate a nonempty sentinel forever. -/
namespace Rule30.ForwardLoom.Drum.Source

theorem drain (b : Bool) (w : Tape) (i : Nat) (h : i≤20*loads b w) :
    state (!b) b w (total (!b) b w+i)=
      cfg (front (!b) b+i) (blanks (20*loads b w-i)) := by
  rw [state,add,←state,stored,records]
  have z := skip (front (!b) b) i (blanks (20*loads b w-i))
  rw [zero_join,Nat.add_sub_of_le h] at z
  exact z

theorem records_left (b : Bool) (w : Tape) (k : Nat) (h : k≤loads b w) :
    state (!b) b w (total (!b) b w+20*k)=
      cfg (front (!b) b) (records (loads b w-k)) := by
  rw [drain _ _ _ (by omega),congr_cfg (p:=front (!b) b+20*k) (q:=front (!b) b)
    (by omega),records,show 20*loads b w-20*k=20*(loads b w-k) by omega]

theorem loop :
    go (cfg 0 sentinel) 20=cfg 0 sentinel := by
  have z := sweep 0 sentinel []
  have v : emit 0 sentinel=sentinel := by decide +kernel
  rw [List.append_nil,List.nil_append,v,show sentinel.length=20 by rfl] at z
  exact z

theorem live (b : Bool) (w : Tape) (k : Nat) :
    state b b w (total b b w+20*k)=cfg 0 sentinel := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero,renewed]
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,state,add,←state,ih,loop]

theorem remains (s : Config) (h : CTS.halted s) (v : Nat) : go s v=s := by
  have f : CTS.next s=s := by rw [CTS.next,show s.tape=[] from h]
  induction v with
  | zero => rfl
  | succ v ih => rw [add,ih];exact f

theorem later (a b : Bool) (w : Tape) {i j : Nat} (u : i≤j)
    (h : CTS.halted (state a b w i)) : CTS.halted (state a b w j) := by
  have g : state a b w j=state a b w i := by
    calc
      _ = go (state a b w i) (j-i) := by rw [state,←add,Nat.add_sub_of_le u]
      _ = _ := remains _ h _
  rw [g];exact h

theorem terminal (b : Bool) (w : Tape) : CTS.halted (state (!b) b w (index (!b) b w)) := by
  rw [index,records_left b w _ (Nat.le_refl _),Nat.sub_self]
  rfl

theorem continuing (b : Bool) (w : Tape) {i : Nat} (h : i<index (!b) b w) :
    ¬ CTS.halted (state (!b) b w i) := by
  intro e
  have g := later (!b) b w (j:=total (!b) b w+(20*loads b w-1)) (by unfold index at h;omega) e
  have l : 0<loads b w := by unfold loads;omega
  rw [drain _ _ _ (by omega),show 20*loads b w-(20*loads b w-1)=1 by omega] at g
  cases g

theorem infinite (b : Bool) (w : Tape) (i : Nat) :
    ¬CTS.halted (state b b w i) := by
  intro e
  have g := later b b w (j:=total b b w+20*i) (by omega) e
  rw [live] at g
  cases g

theorem stopped (a b : Bool) (w : Tape) (i : Nat) :
    CTS.halted (state a b w i) ↔ a≠b ∧ index a b w≤i := by
  by_cases e : a=b
  · subst a
    exact ⟨fun h => False.elim (infinite b w i h),fun h => False.elim (h.1 rfl)⟩
  have g : a=(!b) := by cases a <;> cases b <;> simp_all
  subst a
  exact ⟨fun h => ⟨e,Nat.le_of_not_gt fun d => continuing b w d h⟩,
    fun h => later _ _ _ h.2 (terminal b w)⟩

theorem halts (a b : Bool) (w : Tape) :
    Halts CTS.next CTS.halted (CTS.initial program (tape a b w)) ↔ a≠b :=
  ⟨fun ⟨i,h⟩ => ((stopped a b w i).mp h).1,fun h =>
    ⟨index a b w,(stopped a b w _).mpr ⟨h,Nat.le_refl _⟩⟩⟩

end Rule30.ForwardLoom.Drum.Source
