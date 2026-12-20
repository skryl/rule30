import Rule30.RingChoiceBlocks
import Rule30.RingChoiceCount

/-!
Thin the selected coordinates to give the same local truth table on
every assignment. The table can cover any fixed finite alphabet,
including a finite set of responses to independent control pins.
-/
namespace Rule30.RingChoice.Box
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {α : Type} [Inhabited α] {n k : Nat}

theorem parts (ix : List Nat) (p : Nat → Bool) :
    (ix.filter p).length+(ix.filter (fun i => !p i)).length=ix.length := by
  induction ix with
  | nil => rfl
  | cons i ix ih =>
    cases h : p i <;> simp [List.filter,h] <;> omega

theorem group (f : Nat → Nat) (ix : List Nat) (m k : Nat)
    (l : ∀j∈ix,f j<m) (b : m*k<ix.length) :
    ∃ c,∃ js : List Nat,js.Sublist ix ∧ k<js.length ∧ ∀j∈js,f j=c := by
  induction m generalizing ix with
  | zero =>
    cases ix with
    | nil => simp at b
    | cons a y => exact False.elim (Nat.not_lt_zero _ (l a (by simp)))
  | succ m ih =>
    let p (i : Nat) := f i==m
    have h := parts ix p
    by_cases a : k<(ix.filter p).length
    · exact ⟨m,ix.filter p,List.filter_sublist,a,
        fun j u => by simpa [p] using (List.mem_filter.mp u).2⟩
    rw [Nat.succ_mul] at b
    have d (j) (u : j∈ix.filter (fun i => !p i)) : f j<m := by
      have e := l j (List.mem_filter.mp u).1
      have t : f j≠m := by simpa [p] using (List.mem_filter.mp u).2
      omega
    obtain ⟨c,js,s,u,v⟩ := ih _ d (by omega)
    exact ⟨c,js,s.trans List.filter_sublist,u,v⟩

theorem named {ix : List Nat} (o : ix.Pairwise (·<·)) (w : Word) (a : w.length=ix.length) :
    ∃g : Nat → Bool,ix.map g=w := by
  induction ix generalizing w with
  | nil => exact ⟨default,(List.length_eq_zero_iff.mp a).symm⟩
  | cons i ix ih =>
    obtain ⟨v,w,rfl⟩ := List.exists_cons_of_ne_nil (show w≠[] by intro e;simp [e] at a)
    obtain ⟨t,s⟩ := List.pairwise_cons.mp o
    obtain ⟨f,rfl⟩ := ih s w (by simpa using a)
    let g (j : Nat) := if j=i then v else f j
    have e : ix.map g=ix.map f := List.map_congr_left
      (fun j h => if_neg (Nat.ne_of_gt (t j h)))
    exact ⟨g,by rw [List.map_cons,e];simp [g]⟩

def Uniform (α : Type) (n k : Nat) :=
  ∀g : Input n → Nat → α,
    ∃ (ix : List Nat) (a : Bool → α),
      ix.Pairwise (·<·) ∧ ix.length=k ∧ (∀j∈ix,j<n) ∧
        ∀ w : Word,w.length=k → ∃x,ix.map (get x)=w ∧ ∀j∈ix,g x j=a (get x j)

theorem select (p : Bound α) (k : Nat) : ∃ n,0<n ∧ Uniform α n k := by
  let t := Bound.two.table p
  obtain ⟨n,h,q⟩ := blocks p Bound.one (t.size*k+1)
  refine ⟨n,by omega,?_⟩
  intro g
  obtain ⟨_,original,a,o,u,l,z⟩ := q (fun _ => ()) g
  obtain ⟨c,js,s,v,e⟩ := group (fun j => t.index (a j)) original t.size k
    (fun _ _ => t.limit _) (by omega)
  obtain ⟨i,r⟩ := List.exists_mem_of_ne_nil js (show js≠[] by intro t;simp [t] at v)
  have d : (js.take k).Sublist original := (List.take_sublist k js).trans s
  have m : (js.take k).length=k := by simp [Nat.min_eq_left (Nat.le_of_lt v)]
  refine ⟨_,a i,o.sublist d,m,fun j u => l _ (d.subset u),?_⟩
  intro w y
  obtain ⟨f,rfl⟩ := named (o.sublist d) w (y.trans m.symm)
  obtain ⟨x,_,a'⟩ := z f
  refine ⟨x,List.map_congr_left (fun j u => (a' j (d.subset u)).1),?_⟩
  intro j b
  have w : a j=a i := t.unique _ _ ((e j ((List.take_sublist k js).subset b)).trans (e i r).symm)
  have k' := a' j (d.subset b)
  rw [k'.1,k'.2,w]

end Rule30.RingChoice.Box
