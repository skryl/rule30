import Rule30.Ruler

/-!
A common change to an unused part of two initial rows can bring a
difference back to adjacent fixed sites. No oracle chooses cells in
the running rows. The proof uses Rule 30's first arrival to open a
gate one site west on one of the two inputs.
-/
namespace Rule30.Grid.Revisit

/-- The two installations may change only strictly west of a.
Any toggles there must be identical on both inputs. -/
structure Patch (x y u v : Row) (a : Int) : Prop where
  east : ∀ i≥a, u i=x i ∧ v i=y i
  pair : ∀ i, (u i ^^ v i)=(x i ^^ y i)
  finite : ∃ b, ∀ i<b, u i=x i ∧ v i=y i

variable {x y u v s z : Row} {a b : Int}

theorem Patch.keep (x y : Row) (a : Int) : Patch x y x y a :=
  ⟨fun _ _ => ⟨rfl,rfl⟩,fun _ => rfl,0,fun _ _ => ⟨rfl,rfl⟩⟩

theorem Patch.join (h : Patch x y u v a) (r : Patch u v s z b)
    (l : b≤a) : Patch x y s z a := by
  obtain ⟨j,f⟩ := h.finite
  obtain ⟨k,g⟩ := r.finite
  refine ⟨fun i t => ?_,fun i => (r.pair i).trans (h.pair i),min j k,fun i t => ?_⟩
  · exact ⟨(r.east i (by omega)).1.trans (h.east i t).1,
      (r.east i (by omega)).2.trans (h.east i t).2⟩
  exact ⟨(g i (by omega)).1.trans (f i (by omega)).1,
    (g i (by omega)).2.trans (f i (by omega)).2⟩

theorem Patch.stable (h : Patch x y u v a) (t : Nat) (j : Int) (l : a+↑t≤j) :
    run u t j=run x t j ∧ run v t j=run y t j :=
  ⟨light_cone fun i p _ => (h.east i (by omega)).1,
   light_cone fun i p _ => (h.east i (by omega)).2⟩

def flip (x : Row) (a : Int) : Row := fun j => if j=a then !x j else x j

theorem together (x y : Row) (a : Int) :
    Patch x y (flip x a) (flip y a) (a+1) := by
  refine ⟨fun i l => ?_,fun i => ?_,a,fun i l => ?_⟩
  · simp [flip,show i≠a by omega]
  · by_cases d : i=a <;> simp [flip,d]
  simp [flip,show i≠a by omega]

theorem reverses (x : Row) (t : Nat) (j : Int) :
    run (flip x (j-↑t)) t j= !run x t j := by
  have h : Rightmost x (flip x (j-↑t)) (j-↑t) := by
    refine ⟨by simp [flip],fun i l => ?_⟩
    rw [flip,if_neg (by omega)]
  have e := (h.after t).1
  rw [Int.sub_add_cancel] at e
  exact (show ∀ c d : Bool,c≠d → d= !c by decide) _ _ e

/-- At a disagreement on j the OR of j-1 and j can be made
different without changing j or any earlier visit to j-1. -/
def door (x : Row) (j : Int) := x (j-1) || x j

theorem select {t : Nat} {j : Int} (h : run x t j≠run y t j) :
    ∃ u v, Patch x y u v (j-↑t) ∧ door (run u t) j≠door (run v t) j := by
  by_cases e : door (run x t) j=door (run y t) j
  · let a := j-1-↑t
    have p : Patch x y (flip x a) (flip y a) (j-↑t) := by
      rw [show j-↑t=a+1 by unfold a;omega]
      exact together _ _ _
    obtain ⟨r,s⟩ := p.stable t j (by omega)
    refine ⟨_,_,p,?_⟩
    rw [door,door,r,s,show a=j-1-↑t from rfl,reverses,reverses]
    exact (show ∀ a b c d : Bool,b≠d → (a || b)=(c || d) →
      (!a || b)≠(!c || d) by decide) _ _ _ _ h e
  exact ⟨x,y,Patch.keep _ _ _,e⟩

/-- Either the next fresh ray already disagrees or it will disagree
one tick later. The two readings are consecutive on the same ray. -/
theorem inward {t : Nat} {j : Int} (h : door (run x t) j≠door (run y t) j) :
    run x t (j-2)≠run y t (j-2) ∨ run x (t+1) (j-1)≠run y (t+1) (j-1) := by
  by_cases p : run x t (j-2)=run y t (j-2)
  · right
    rw [run,run,step,step,localRule,localRule,Int.sub_add_cancel,
      show j-1-1=j-2 by omega,p]
    exact fun e => h (Bool.xor_right_inj.mp e)
  exact Or.inl p

theorem seek (n : Nat) {t : Nat} (h : run x t (2+↑n)≠run y t (2+↑n)) :
    ∃ u v k j, Patch x y u v (2+↑n-↑t) ∧ t≤k ∧ k≤t+n ∧
      (j=2 ∨ j=3) ∧ run u k j≠run v k j := by
  induction n using Nat.strongRecOn generalizing x y t with
  | ind n ih =>
    by_cases p : n≤1
    · exact ⟨x,y,t,2+↑n,Patch.keep _ _ _,by omega,by omega,by omega,h⟩
    obtain ⟨w,r,d,e⟩ := select h
    rcases inward e with a|a
    · rw [show (2:Int)+↑n-2=2+↑(n-2:Nat) by omega] at a
      obtain ⟨u,v,k,j,q,b,c,f,g⟩ := ih (n-2) (by omega) a
      exact ⟨u,v,k,j,d.join q (by omega),b,by omega,f,g⟩
    rw [show (2:Int)+↑n-1=2+↑(n-1:Nat) by omega] at a
    obtain ⟨u,v,k,j,q,b,c,f,g⟩ := ih (n-1) (by omega) a
    exact ⟨u,v,k,j,d.join q (by omega),by omega,by omega,f,g⟩

end Rule30.Grid.Revisit
