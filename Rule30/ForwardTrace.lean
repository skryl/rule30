import Rule30.Front
import Rule30.Locality

/-!
A rightmost difference reaches a stationary site at an exact tick.
Agreement strictly to its right suffices to transport XOR as well.
-/
namespace Rule30

structure FirstAt (x y : Row) (site : Int) (t : Nat) : Prop where
  before : ∀ k<t, run x k site=run y k site
  different : run x t site≠run y t site

variable {x y : Row} {site j : Int} {t : Nat}

theorem FirstAt.flip (h : FirstAt x y site t) :
    run x t site=(!run y t site) := Bool.eq_not_of_ne h.different

theorem FirstAt.symm (h : FirstAt x y site t) : FirstAt y x site t :=
  ⟨fun k g => (h.before k g).symm,Ne.symm h.different⟩

theorem Rightmost.firstAt (h : Rightmost x y j) (e : j+(t:Int)=site) :
    FirstAt x y site t := by
  subst site
  exact ⟨fun k g => (h.after k).2 _ (by omega),(h.after t).1⟩

theorem Rightmost.reaches (h : Rightmost x y j) (a : j≤site) :
    FirstAt x y site (site-j).toNat :=
  h.firstAt (by omega)

/-- Agreement strictly to the right is enough for the XOR at arrival. -/
theorem column_xor (h : ∀ i>j, x i=y i) (e : j+(t:Int)=site) :
    (run x t site ^^ run y t site)=(x j ^^ y j) := by
  by_cases p : x j=y j
  · have u : ∀ k≥j, x k=y k := by
      intro k g
      rcases (show j=k ∨ j<k by omega) with rfl|v
      · exact p
      exact h _ v
    have v : run x t site=run y t site := light_cone (fun k lo _ => u k (by omega))
    rw [p,v,Bool.xor_self,Bool.xor_self]
  have r : Rightmost x y j := ⟨p,h⟩
  rw [(r.firstAt e).flip,Bool.eq_not_of_ne p]
  simp

end Rule30
