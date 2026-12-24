import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareAge

/-! The first difference in the generated word reaches the pair at a
predictable time. This proof uses the west-moving characteristics and
does not need to hold any of the eastern bits fixed. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age

def differs (u v : Marker.Tape) (j : Nat) :=
  u j≠v j ∧ ∀k,k<j → u k=v k

def depth (s : Source) (n j : Nat) :=
  differs (read (word s 0) 0) (read (word s n) 0) j

private theorem earliest (F : Nat → Prop) (i : Nat) (h : F i) :
    ∃j,j≤i ∧ F j ∧ ∀k,k<j → ¬F k := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases g : ∃k,k<i ∧ F k
    · obtain ⟨k,l,f⟩ := g
      obtain ⟨j,hj,hf,he⟩ := ih k l f
      exact ⟨j,by omega,hf,he⟩
    exact ⟨i,by omega,h,fun k l f => g ⟨k,l,f⟩⟩

theorem locate (s : Source) {n : Nat} (pos : 0<n) :
    ∃j,j≤7+2*n ∧ depth s n j := by
  have g : read (word s 0) 0 (7+2*n)≠read (word s n) 0 (7+2*n) := by
    rw [installed,read,Marker.slice,Rule30.run,
      show (-3:Int)-↑(0:Nat)-↑(7+2*n:Nat)= -10-2*↑n by omega,(westEdge s n).1]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 200<2^8)
      (Nat.pow_le_pow_right (by decide) (show 8≤7+2*n by omega)))]
    decide
  obtain ⟨j,l,f,e⟩ := earliest (fun k => read (word s 0) 0 k≠read (word s n) 0 k) _ g
  exact ⟨j,l,f,fun k h => Classical.byContradiction (e k h)⟩

private theorem moved {u v : Marker.Tape} {j : Nat} (h : differs u v j) (l : 2≤j) :
    differs (Marker.shift u) (Marker.shift v) (j-2) := by
  constructor
  · rw [Marker.shift,Marker.shift,show j-2+2=j by omega,
      h.2 (j-2+1) (by omega),h.2 (j-2) (by omega)]
    have f := h.1
    generalize (v (j-2+1) || v (j-2))=a
    generalize u j=b at f ⊢
    generalize v j=c at f ⊢
    cases a <;> cases b <;> cases c <;> first | contradiction | decide
  intro k hk
  rw [Marker.shift,Marker.shift,h.2 _ (by omega),h.2 _ (by omega),h.2 _ (by omega)]

theorem approach {x y : Row} {j : Nat}
    (h : differs (read x 0) (read y 0) j) (t : Nat) (l : 2*t≤j) :
    differs (read x t) (read y t) (j-2*t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [read,read,Marker.recur,Marker.recur,show j-2*(t+1)=j-2*t-2 by omega]
    exact moved (ih (by omega)) (by omega)

theorem arrival {s : Source} {n j : Nat} (h : depth s n j) :
    first (word s n) (j/2) := by
  constructor
  · have g := (approach h (j/2) (by omega)).1
    unfold changed
    rw [←quiet s]
    intro eq
    rcases (show j-2*(j/2)=0 ∨ j-2*(j/2)=1 by omega) with a|a
    · rw [a] at g
      exact g (congrArg Prod.fst eq.symm)
    rw [a] at g
    exact g (congrArg Prod.snd eq.symm)
  intro k hk
  have g := (approach h k (by omega)).2
  exact fun neq => neq ((Prod.ext (g 0 (by omega)).symm
    (g 1 (by omega)).symm).trans (quiet s k))

theorem timely (s : Source) {n : Nat} (pos : 0<n) :
    ∃t,t≤n+3 ∧ first (word s n) t := by
  obtain ⟨j,l,g⟩ := locate s pos
  exact ⟨j/2,by omega,arrival g⟩

theorem hit_iff (s : Source) (n : Nat) : hit (word s n) ↔ 0<n := by
  constructor
  · rintro ⟨t,h⟩
    by_cases f : n=0
    · subst n
      exact False.elim (h (quiet s t))
    omega
  intro pos
  obtain ⟨t,_,h⟩ := timely s pos
  exact ⟨t,h.1⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age
