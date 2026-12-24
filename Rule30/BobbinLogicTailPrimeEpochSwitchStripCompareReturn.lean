import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareDrive

/-! At the first completed comparison, the terminal state is
distinguished from the two continuing states. Every nonterminal
case returns to the same two-timer representation. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Loop

theorem branch {x : Row} {a b : Nat} {d : Bool} {v : Word} (h : ready x a b d v) :
    let z := walk x (min a b)
    p z=decide (b<a) ∧ q z=decide (a<b) ∧
      (write z).1=(if a<b then false else d) ∧
      (write z).2=output a b d ∧
      step z=(if a<b then frame z 16 16 else if a=b then z else frame z 32 (-16)) := by
  have g := signals h (min a b)
  simp only [show (min a b<a)=(b<a) by apply propext;omega,
    show (min a b<b)=(a<b) by apply propext;omega] at g
  refine ⟨g.1,g.2,?_⟩
  dsimp only
  rw [(outputs (survives h _)).2.2,step,g.1,g.2]
  rcases Nat.lt_trichotomy a b with l|l|l
  · simp [selected,output,l,show ¬b<a by omega,show a≠b by omega,ticks,shift]
  · subst b
    simp [selected,output,ticks,shift]
    funext j
    simp [frame,Rule30.run]
  simp [selected,output,l,show ¬a<b by omega,show a≠b by omega,ticks,shift]

theorem returns {x : Row} {a b : Nat} {d : Bool} {v : Word} (h : ready x a b d v)
    (k : Nat) :
    let z := walk x k
    let n := stages a b (k+1)
    let w := store true d v n
    ready (step z) (a-(k+1)) (b-(k+1)) d w ∧
      w.length=v.length+12*n ∧ (∀u,store true d u n=w → u=v) ∧
      write (step z)=selected (decide (k+1<a)) (decide (k+1<b)) d := by
  have f := survives h (k+1)
  have g := (outputs f).2.2
  rw [(signals h _).1,(signals h _).2] at g
  exact ⟨f,space _ _ _ _,fun u l => retains _ _ _ _ _ l,g⟩

theorem payload {x : Row} {a b : Nat} {d : Bool} {v : Word} (h : ready x a b d v)
    (k : Nat) :
    let z := walk x k
    let n := stages a b k
    channel z (east (b-k)) (register true d++store true d v n) := by
  have f := survives h k
  have g := destination (a-k) (b-k) true d (store true d v (stages a b k)) 0 (Nat.zero_le _)
  simp only [Nat.mul_zero,Rule30.run,Int.natCast_zero,Int.mul_zero,Int.sub_zero,
    result,store] at g
  dsimp only
  intro j
  rw [f _ (by unfold east;omega),g]

theorem memory {x : Row} {a b : Nat} {d : Bool} {v : Word} (h : ready x a b d v)
    (k : Nat) : (store true d v (stages a b (k+1))).length=
      (store true d v (stages a b k)).length+
        (if p (walk x k) then 48 else 0)+(if q (walk x k) then 24 else 0) := by
  rw [space,space]
  have g := cost a b k
  rw [(signals h k).1,(signals h k).2]
  unfold elapsed ticks at g
  simp only [decide_eq_true_eq,Nat.sub_pos_iff_lt] at g ⊢
  by_cases l : k<a <;> by_cases r : k<b <;> simp [l,r] at g ⊢ <;> omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Loop
