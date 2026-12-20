import Rule30.RingChoiceBox

/-!
Every freely assignable binary sequence admits a shorter such sequence
on which each chosen coordinate's nuisance label depends only on the bit
at that coordinate. The labels may be arbitrary functions of the entire
original input. This uses only finite pigeonhole on tables of responses.
-/
namespace Rule30.RingChoice.Box
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

abbrev Input (n : Nat) := Fin n → Bool
variable {α β : Type} [Inhabited α] [Inhabited β] {n : Nat}

def get (x : Input n) (i : Nat) : Bool := if l : i<n then x ⟨i,l⟩ else false
def spike (m : Nat) (x : Input n) (r : Nat) : Input (n+m+1) :=
  fun j => if t : j.val<n then x ⟨j,t⟩ else decide (j.val=n+r)

theorem before (m : Nat) (x : Input n) (r i : Nat) (l : i<n) :
    get (spike m x r) i=get x i := by
  simp [get,spike,l,show i<n+m+1 by omega]

theorem after (m : Nat) (x : Input n) (r i : Nat) (l : i≤m) :
    get (spike m x r) (n+i)=decide (i=r) := by
  simp [get,spike,show n+i<n+m+1 by omega,show ¬n+i<n by omega]

def limit (p : Bound α) (q : Bound β) (n : Nat) :=
  (Bound.two.vector n).table (q.pair (p.vector n))

def FreeSet (α β : Type) (n k : Nat) :=
  ∀ (f : Input n → β) (g : Input n → Nat → α),
    ∃ (c : β) (ix : List Nat) (a : Nat → Bool → α),
      ix.Pairwise (·<·) ∧ ix.length=k ∧ (∀j∈ix,j<n) ∧
        ∀w : Nat → Bool,∃x,f x=c ∧ ∀j∈ix,get x j=w j ∧ g x j=a j (w j)

theorem previous (p : Bound α) (q : Bound β) (k : Nat) (n : Nat)
    (h : FreeSet α (β × α × α) n k) :
    FreeSet α β (n+(limit p q n).size+1) (k+1) := by
  intro f g
  let m := (limit p q n).size
  let table (r : Nat) (x : Input n) := (f (spike m x r),
    fun i : Fin n => g (spike m x r) i.val)
  obtain ⟨u,v,s,t,e⟩ := (limit p q n).collide table
  change v≤m at t
  let j := n+u
  let fg (x : Input n) := (f (spike m x u),g (spike m x v) j,g (spike m x u) j)
  obtain ⟨⟨c,l,r⟩,ix,a,ord,len,lo,wit⟩ := h fg (fun x => g (spike m x u))
  refine ⟨c,ix++[j],fun i b => if i=j then (if b then r else l) else a i b,
    ?_,by simp [len],?_,?_⟩
  · rw [List.pairwise_append]
    exact ⟨ord,by simp,by
      intro i h y hy
      rw [List.mem_singleton.mp hy]
      have := lo i h
      unfold j;omega⟩
  · intro i d
    change i<n+m+1
    rcases List.mem_append.mp d with d|d
    · have := lo i d;omega
    rw [List.mem_singleton.mp d]
    unfold j;omega
  intro w
  obtain ⟨x,p,a'⟩ := wit w
  simp only [fg,Prod.mk.injEq] at p
  have same := congrFun e x
  have first := congrArg Prod.fst same
  have second (i : Fin n) := congrFun (congrArg Prod.snd same) i
  change f (spike m x u)=f (spike m x v) at first
  dsimp only
  cases b : w j with
  | false =>
    refine ⟨spike m x v,first.symm.trans p.1,?_⟩
    intro i h
    rcases List.mem_append.mp h with h|h
    · have d := lo i h
      have eq : i≠j := by unfold j;omega
      have cv : g (spike m x u) i=g (spike m x v) i := second ⟨i,d⟩
      rw [before _ _ _ _ d,if_neg eq,←cv]
      exact a' _ h
    rw [List.mem_singleton.mp h,b,if_pos rfl]
    exact ⟨(after m x v u (by omega)).trans (decide_eq_false (by omega)),p.2.1⟩
  | true =>
    refine ⟨spike m x u,p.1,?_⟩
    intro i h
    rcases List.mem_append.mp h with h|h
    · have d := lo i h
      rw [before _ _ _ _ d,if_neg (show i≠j by unfold j;omega)]
      exact a' _ h
    rw [List.mem_singleton.mp h,b,if_pos rfl]
    exact ⟨(after m x u u (by omega)).trans (decide_eq_true rfl),p.2.2⟩

theorem blocks (p : Bound α) (q : Bound β) (k : Nat) :
    ∃ n,k≤n ∧ FreeSet α β n k := by
  induction k generalizing β with
  | zero =>
    exact ⟨0,Nat.le_refl _,fun f _ => ⟨f default,[],default,by simp,rfl,by simp,
      fun _ => ⟨default,rfl,by simp⟩⟩⟩
  | succ k ih =>
    obtain ⟨n,l,h⟩ := ih (q.pair (p.pair p))
    exact ⟨_,by omega,previous p q k n h⟩

end
end Rule30.RingChoice.Box
