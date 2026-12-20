import Rule30.BlankCodeEdge

/-!
For every temporal gap h there is a first moving column that fails
to repeat after h ticks. Once that column settles it differs at
every comparison. It has a permanently low western neighbor and
a permanently high eastern neighbor.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {h u : Nat} {j : Int}

def Matches (x : Row) (h t : Nat) (j : Int) :=
  ∀i, i<j → rim x t i=rim x (t+h) i

theorem Matches.next (e : Matches x h t j) : Matches x h (t+1) j := by
  intro i l
  rw [show t+1+h=t+h+1 by omega,follow,follow,e _ (by omega),e _ (by omega),e _ l]

theorem Matches.later (e : Matches x h t j) (l : t≤u) : Matches x h u j := by
  induction l with
  | refl => exact e
  | step _ ih => exact ih.next

theorem broken (p : 0<h) (a : Center.Edge x b) (t : Nat) :
    ¬Matches x h t (b+↑(limit h)) := by
  intro ok
  exact restless p (edge a t) fun i l => by rw [rim_add,←ok i l]

theorem last (p : 0<h) (a : Center.Edge x b) :
    ∃ j : Int, b≤j ∧ j<b+↑(limit h) ∧ (∃ t, Matches x h t j) ∧
    ∀u, ¬Matches x h u (j+1) := by
  have go (n : Nat) (none : ∀t, ¬Matches x h t (b+↑n)) :
      ∃ j : Int, b≤j ∧ j<b+↑n ∧ (∃ t, Matches x h t j) ∧ ∀u, ¬Matches x h u (j+1) := by
    induction n with
    | zero =>
      have start : Matches x h 0 (b+↑(0:Nat)) := by
        intro i l
        rw [(edge a 0).2 _ (by omega),(edge a _).2 _ (by omega)]
      exact False.elim (none 0 start)
    | succ n ih =>
      by_cases seen : ∃t, Matches x h t (b+↑n)
      · refine ⟨b+↑n,by omega,by omega,seen,?_⟩
        simpa only [Int.natCast_succ,←Int.add_assoc] using none
      obtain ⟨k,l,r,v,z⟩ := ih (fun t g => seen ⟨t,g⟩)
      exact ⟨k,l,by omega,v,z⟩
  exact go (limit h) (broken p a)

structure Switch (x : Row) (h t : Nat) (j : Int) : Prop where
  past : ∀u, t≤u → Matches x h u j
  changes : ∀u, t≤u → rim x u j ≠ rim x (u+h) j

theorem Switch.low (s : Switch x h t j) (l : t≤u) : rim x u (j-1)=false := by
  have next := s.changes (u+1) (by omega)
  rw [show u+1+h=u+h+1 by omega,follow,follow] at next
  have a := s.past u l
  rw [←a (j-2) (by omega),←a (j-1) (by omega)] at next
  cases r : rim x u (j-1)
  · rfl
  · rw [r,Bool.true_or,Bool.true_or] at next
    contradiction

theorem Switch.set (s : Switch x h t j) (l : t≤u) :
    rim x (u+1) (j+1)=(rim x u j || rim x u (j+1)) := by
  rw [follow,show j+1-2=j-1 by omega,Int.add_sub_cancel,s.low l,Bool.false_xor]

theorem Switch.high (s : Switch x h t j) : ∃ v, t≤v ∧ ∀u, v≤u → rim x u (j+1)=true := by
  have hit : ∃ i, t≤i ∧ rim x i j=true := by
    cases e : rim x t j
    · have q := s.changes t (by omega)
      rw [e] at q
      exact ⟨t+h,by omega,by cases r : rim x (t+h) j <;> simp_all⟩
    · exact ⟨t,by omega,e⟩
  obtain ⟨i,k,q⟩ := hit
  refine ⟨i+1,by omega,fun u l => ?_⟩
  induction l with
  | refl => rw [s.set k,q,Bool.true_or]
  | step h ih => rw [s.set (Nat.le_trans (Nat.le_succ_of_le k) h),ih,Bool.or_true]

/-- Every comparison gap exhibits a persistent, guarded change.
The same location works for every sufficiently late sampling phase. -/
theorem switch (p : 0<h) (a : Center.Edge x b) :
    ∃ (j : Int) (t : Nat), b≤j ∧ j<b+↑(limit h) ∧ Switch x h t j ∧
      ∀ u, t≤u → rim x u (j-1)=false ∧ rim x u (j+1)=true := by
  obtain ⟨j,l,r,⟨t,e⟩,q⟩ := last p a
  have s : Switch x h t j := by
    refine ⟨fun _ h => e.later h,fun u hu eq => q u ?_⟩
    intro i hi
    by_cases d : i<j
    · exact e.later hu i d
    rwa [show i=j by omega]
  obtain ⟨v,hv,z⟩ := s.high
  exact ⟨j,v,l,r,⟨fun i a => s.past i (by omega),fun i a => s.changes i (by omega)⟩,
    fun i a => ⟨s.low (by omega),z i a⟩⟩

end Rule30.BlankCode
