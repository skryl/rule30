import Rule30.ForwardLoomDepthSource

/-! Compose exact source paths up to their first possible mark. -/
namespace Rule30.SparseTag.Depth

def Walk (s : State) (i : Nat) (c : State) :=
  At s i=c ∧ ∀j<i,¬Mark (At s j)

namespace Walk
variable {s c d : State} {i j : Nat}

theorem refl (x : State) : Walk x 0 x := ⟨rfl,by intro _ l;omega⟩

theorem compose (a : Walk s i c) (b : Walk c j d) : Walk s (i+j) d := by
  refine ⟨by rw [plus,a.1,b.1],?_⟩
  intro k l
  by_cases g : k<i
  · exact a.2 _ g
  rw [show k=i+(k-i) by omega,plus,a.1]
  exact b.2 _ (by omega)

theorem sweep {q r : Phase} {u v : Bits} (a : Sweep q u r v False) (w : Bits) :
    Walk (atPhase q (u++w)) u.length (atPhase r (w++v)) :=
  ⟨a.arrival _,fun k h b => (a.alarm _).mpr ⟨k,h,b⟩⟩

theorem pass {q r : Phase} {u v : Bits} (a : Sweep q u r v False) :
    Walk (atPhase q u) u.length (atPhase r v) := by
  simpa using sweep a []

theorem live (a : Walk s i c) (l : c.tape≠[]) :
    ∀ k<i,¬CTS.halted (At s k) := by
  intro k h t
  have f (u : Nat) : At (At s k) u=At s k := by
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [At,iterateSource,show CTS.next (At s k)=At s k by rw [CTS.next,t]]
      exact ih
  apply l
  rw [←a.1,show i=k+(i-k) by omega,plus,f]
  exact t

end Walk

variable (m : Nat) (b : Bool)

theorem initial :
    Walk (CTS.initial program (raw m m b)) (size m m) (stage m b) := by
  rw [←length m m b]
  exact Walk.pass (load _)

theorem first : Pass 0 (group 1) 7 [] False :=
  (check 0 [some true]).iff (by decide +kernel)

theorem second : Pass 7 (group 1) 0 (group 1) False :=
  (check 7 [some true]).iff (by decide +kernel)

theorem keep : Pass 7 [Duel.tag b] 0 [Duel.tag b] False := by
  cases b
  · exact (check 7 [some false]).iff (by decide +kernel)
  exact copy

theorem twice : Pass 0 (group (2*m)) 0 (group m) False := by
  induction m with
  | zero => exact idle _
  | succ m ih =>
    rw [Nat.mul_succ,add,show group 2=group 1++group 1 from add 1 1,add m 1]
    exact app ih (app first second)

theorem shrink : Pass 0 (arm (2*m+1) b) 0 (arm m b) False := by
  rw [arm,add,List.append_assoc,arm]
  exact app (twice m) (app first (keep b))

theorem reduce :
    Walk (stage (2*m+1) b) (14*(2*m+1+1)) (stage m b) := by
  have a : Pass 0 (line (2*m+1) (2*m+1) b) 0 (line m m b) False :=
    app (shrink m b) (shrink m true)
  have h := Walk.pass a
  rw [lineSize,line,arm,arm] at h
  simp only [List.length_append,List.length_cons,List.length_nil,count] at h
  rw [show 14*(2*m+1+1)=7*(2*m+1+1+(2*m+1+1)) by omega]
  exact h

end Rule30.SparseTag.Depth
