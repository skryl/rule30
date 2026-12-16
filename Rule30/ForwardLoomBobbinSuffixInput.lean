import Rule30.ForwardLoomBobbinSuffixErase

/-! After every X/Y prefix, arbitrary continuations can reproduce every Bobbin tape from the end of its first sweep onward. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Suffix

open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
variable {n m : Nat} {w u v : Tape}

theorem costCount (q : Digit) (u : Word) : (count q u).ones.length≤u.length := by
  induction u generalizing q with
  | nil => exact Nat.zero_le _
  | cons b u ih =>
    cases b
    · rw [count,List.length_cons]
      have := ih (q+1)
      omega
    rw [count,pre,List.length_append,List.length_cons]
    have := ih q
    simp only [List.length_cons,List.length_nil]
    omega

theorem records (u : Word) :
    ∃m,m≤budget (2*u.length)+3 ∧ ∀s : State,∃v : Word,
      turns (scan 0 (load (u++v))) m=s ∧ v.length+1≤5^m*(s.ones.length+1) := by
  obtain ⟨q,n,l,h⟩ := arbitrary _ _ (costCount 1 u)
  refine ⟨2+n,by omega,?_⟩
  intro s
  obtain ⟨v,e,b⟩ := h s
  refine ⟨steer (count 1 u).write q v,?_,?_⟩
  · rw [turns.add,transduction,count.append,chosen]
    exact e
  have := Fifo.cost (count 1 u).write q v
  rw [Nat.pow_add,Nat.mul_assoc]
  omega

theorem emptyTail {s : State} (e : (turns s n).ones=[]) (m : Nat) :
    (turns s (n+m)).ones=[] := by
  induction m with
  | zero => exact e
  | succ m ih => rw [Nat.add_succ,turns,turn,ih,send.nil]

theorem preserve {s r : State} (e : turns s n=r) : drains s ↔ drains r := by
  subst r
  constructor
  · rintro ⟨k,u⟩
    exact ⟨k,by rw [←turns.add,Nat.add_comm];exact emptyTail u n⟩
  rintro ⟨k,u⟩
  exact ⟨n+k,by rw [turns.add];exact u⟩

def exhausts (w : Word) := ∃t,line source w t=[]

theorem same {u : Word} {s : State} (e : turns (scan 0 u) m=s) :
    exhausts u ↔ drains s := (halt _).trans (preserve e)

theorem both (u : Word) :
    ∃ v w, exhausts (load (u++v)) ∧ ¬exhausts (load (u++w)) := by
  obtain ⟨m,_,f⟩ := records u
  obtain ⟨v,g,_⟩ := f ⟨0,[]⟩
  obtain ⟨w,h,_⟩ := f ⟨1,[2]⟩
  refine ⟨v,w,(same g).mpr ⟨0,rfl⟩,?_⟩
  have l (i : Nat) : turns ⟨1,[2]⟩ i=⟨1,[2]⟩ := by
    induction i with
    | zero => rfl
    | succ i ih => rw [turns,ih];rfl
  intro x
  obtain ⟨i,e⟩ := (same h).mp x
  rw [l] at e
  contradiction

open HiddenTile.Ivy.Fifo (table tick)

theorem later {u v : Word} (e : turns (scan 0 u) m=scan 0 v) (k : Nat) :
    line source u (stamp u (m+1)+k)=line source v (v.length+k) := by
  have f : read u (stamp u m)=read v 0 := by rw [Fifo.exact,e];rfl
  have g : phase (stamp u (m+1))=phase v.length := by
    have a := congrArg State.write f
    rw [read,read,scan.write,scan.write,Nat.zero_add] at a
    exact a
  induction k with
  | zero =>
    have h := produced v 0
    rw [Nat.zero_add] at h
    rw [Nat.add_zero,Nat.add_zero,stamp,produced,f]
    exact h.symm
  | succ k ih =>
    have h : table source (stamp u (m+1)+k)=table source (v.length+k) := by
      change birth (phase _)=birth (phase _)
      apply congrArg birth
      apply Fin.ext
      have r := congrArg Fin.val g
      change stamp u (m+1)%5=v.length%5 at r
      change (stamp u (m+1)+k)%5=(v.length+k)%5
      omega
    change line source u (stamp u (m+1)+k+1)=line source v (v.length+k+1)
    rw [tick,tick _ v,h,ih]

theorem arbitraryTape (u : Word) :
    ∃m,m≤budget (2*u.length)+3 ∧ ∀v : Word,∃w : Word,
      (exhausts (load (u++w)) ↔ exhausts v) ∧
      ∀k,line source (load (u++w)) (stamp (load (u++w)) (m+1)+k)=
        line source v (v.length+k) := by
  obtain ⟨m,l,h⟩ := records u
  refine ⟨m,l,?_⟩
  intro v
  obtain ⟨w,e,_⟩ := h (scan 0 v)
  exact ⟨w,(same e).trans (halt v).symm,later e⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Suffix
