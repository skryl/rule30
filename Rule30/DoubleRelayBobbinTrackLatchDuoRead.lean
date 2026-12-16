import Rule30.DoubleRelayBobbinTrackLatchDuoStep

/-! Every high pulse on either physical installation has exactly one
antecedent in the original source. The added commands never emit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo
open HiddenTile.Ivy.Fifo (Word line tick)
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur (heads)
set_option Elab.async false

variable {P v : Word} {i j : Nat} {H : Prop}

theorem live (h : Emitter P v H) (i : Nat) : line (program P) (tape v) i≠[] := by
  intro z
  have empty (k : Nat) : line (program P) (tape v) (i+k)=[] := by
    induction k with
    | zero => exact z
    | succ k ih => rw [←Nat.add_assoc,tick,ih];rfl
  have a := empty (rank P v i-i)
  rw [Nat.add_sub_of_le (bound P v i)] at a
  obtain ⟨b,u,e⟩ := List.exists_cons_of_ne_nil (show original P v i≠[] from h.ongoing i)
  change expanded P v (rank P v i)=[] at a
  rw [retained h,e,stretch] at a
  simp at a

theorem actual (h : Emitter P v H) (lit : Bool) (i : Nat) :
    samples P v lit i=heads (program P) (tape v) i := by
  cases lit
  · exact ForwardLoom.Spur.Walker.true_bit _ _ i (live h i)
  exact TrackOrigin.genuine (live h i)

theorem source (P v : Word) (i : Nat) :
    head P v i=true ↔ High (initial P v) i := Bell.head P v i

theorem sample_at (h : Emitter P v H) (lit : Bool) (i : Nat) :
    samples P v lit (pos P v i)=head P v i := by
  rw [actual h]
  change (expanded P v _).headD false=_
  obtain ⟨b,u,e⟩ := List.exists_cons_of_ne_nil (show original P v i≠[] from h.ongoing i)
  rw [at_bit (retained h i) e,head,e]
  rfl

theorem receive (h : Emitter P v H) (lit : Bool) (j : Nat) :
    samples P v lit j=true ↔ ∃i,High (initial P v) i ∧ pos P v i=j := by
  constructor
  · intro y
    obtain ⟨i,l,r⟩ := cover P v j
    rcases Nat.lt_trichotomy j (pos P v i) with a|a|a
    · obtain ⟨b,u,e⟩ := List.exists_cons_of_ne_nil (show original P v i≠[] from h.ongoing i)
      have t := retained h i
      rw [e,stretch] at t
      rw [pos,head,e,List.headD_cons] at a
      rw [actual h,Span.silent (p:=program P) (w:=tape v) t l a] at y
      contradiction
    · rw [a,sample_at h] at y
      exact ⟨i,(source _ _ _).mp y,a.symm⟩
    rw [rank] at r
    rw [actual h,Span.silent (p:=program P) (w:=tape v) (advance h i (retained h i)) a r] at y
    contradiction
  rintro ⟨i,a,rfl⟩
  rw [sample_at h,source]
  exact a

theorem rank_gap (a : Bell.Adj (initial P v) i j) :
    rank P v j-rank P v i=j-i+pre i true+post i true := by
  have b := a.2.2.1
  obtain ⟨m,rfl⟩ : ∃m,j=i+(m+1) := ⟨j-i-1,by omega⟩
  obtain ⟨y,z1,z2,e⟩ := a
  clear b z1 z2
  induction m with
  | zero => rw [rank,(source _ _ _).mpr y];omega
  | succ m ih =>
    have z : head P v (i+(m+1))=false := Bool.eq_false_iff.mpr (fun f =>
      e _ (by omega) (by omega) ((source _ _ _).mp f))
    rw [←Nat.add_assoc i (m+1),rank,z,pre,post,if_neg (by simp),if_neg (by simp)]
    specialize ih (fun q l r => e q l (by omega))
    have := rank_grows P v (show i<i+(m+1) by omega)
    omega

theorem next_gap (a : Bell.Adj (initial P v) i j) :
    pos P v j-pos P v i=j-i+post i true+pre j true := by
  have := rank_gap a
  have := rank_grows P v a.2.2.1
  rw [pos,pos,(source _ _ _).mpr a.1,(source _ _ _).mpr a.2.1]
  omega

theorem adjacent (h : Emitter P v H) (a : Bell.Adj (initial P v) i j) :
    Bell.Adj (CTS.initial (program P) (tape v)) (pos P v i) (pos P v j) := by
  have z (k : Nat) : High (CTS.initial (program P) (tape v)) k ↔
        ∃i,High (initial P v) i ∧ pos P v i=k := by
    rw [←receive h false,actual h,heads]
    change (line (program P) (tape v) k).head?=some true ↔ _
    cases line (program P) (tape v) k <;> simp
  refine ⟨(z _).mpr ⟨i,a.1,rfl⟩,(z _).mpr ⟨j,a.2.1,rfl⟩,grows P v a.2.2.1,?_⟩
  intro k l r g
  obtain ⟨m,y,rfl⟩ := (z _).mp g
  have rev (s t : Nat) (u : pos P v s<pos P v t) : s<t := by
    rcases Nat.lt_trichotomy s t with b|rfl|b
    · exact b
    · omega
    exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt (grows P v b)) u)
  exact a.2.2.2 m (rev _ _ l) (rev _ _ r) y

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo
