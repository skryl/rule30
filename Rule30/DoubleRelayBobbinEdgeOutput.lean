import Rule30.DoubleRelayBobbinEdgeFind

/-! A bounded-delay reader can identify both data samples from the
stream alone. Store the bit two commands before the rise and check
either the fall itself or the bit sixteen commands earlier. -/
namespace Rule30.DoubleRelay.Bobbin.Eight.Edge
set_option Elab.async false

variable {n : Nat} {x : Nat → Bool}

def shared (x : Nat → Bool) (t u : Nat) :=
  u - if x (t-2) then 16 else 0

theorem stored (h : 0<n) (g : Trace n x) (k : Nat) :
    x (pin grow n k)=decision grow n k ∧ x (readAt n k)=decision grow n k := by
  obtain ⟨_,a,b⟩ := g (pin grow n k)
  obtain ⟨_,c,d⟩ := g (readAt n k)
  obtain ⟨l,r⟩ := both n k h
  exact ⟨b.trans (l.2 _ a).1,d.trans (r.2 _ c).1⟩

theorem times (h : 0<n) (g : Trace n x) (k : Nat) :
    let t := clock grow n (k+1)
    let u := middle n (k+1)
    t-2=pin grow n k ∧ shared x t u=readAt n k ∧
    x (t-2)=decision grow n k ∧ x (shared x t u)=decision grow n k := by
  dsimp only
  have a := (boundary grow n k (positive n k h)).1
  have b : clock grow n (k+1)-2=pin grow n k := by omega
  obtain ⟨p,r⟩ := stored h g k
  have e : shared x (clock grow n (k+1)) (middle n (k+1))=readAt n k := by
    rw [shared,b,p,middle,value,expansion,readAt,index,decision]
    split <;> simp_all only [decide_eq_true_eq,decide_eq_false_iff_not] <;> omega
  rw [b,e,p,r]
  simp

theorem output (h : 0<n) (g : Trace n x) (t u : Nat) :
    Edges x t u ↔
      ∃k,t=clock grow n (k+1) ∧ u=middle n (k+1) ∧
        t-2=pin grow n k ∧ shared x t u=readAt n k ∧
        x (t-2)=decision grow n k ∧ x (shared x t u)=decision grow n k := by
  rw [edges h g]
  constructor
  · rintro ⟨k,rfl,rfl⟩
    exact ⟨k,rfl,rfl,times h g k⟩
  rintro ⟨k,a,b,_⟩
  exact ⟨k,a,b⟩

theorem verified (h : 0<n) (g : Trace n x) (t u : Nat) (e : Edges x t u) :
    x (t-2)=x (shared x t u) ∧
    Reads n (t-2) (x (t-2)) (input 2) ∧ Reads n (shared x t u) (x (t-2)) W := by
  obtain ⟨k,_,_,a,b,c,d⟩ := (output h g t u).mp e
  refine ⟨c.trans d.symm,?_⟩
  rw [c,a,b]
  exact both _ _ h

theorem repeated (h : 0<n) (g : Trace n x) (k : Nat) :
    Edges x (clock grow n (k+1)) (middle n (k+1)) ∧
    x (clock grow n (k+1)-2)=decision grow n k := by
  exact ⟨(edges h g _ _).mpr ⟨_,rfl,rfl⟩,(times h g k).2.2.1⟩

end Rule30.DoubleRelay.Bobbin.Eight.Edge
