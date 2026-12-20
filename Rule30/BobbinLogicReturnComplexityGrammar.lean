import Rule30.BobbinLogicReturnComplexityBinary

/-! Count straight-line instructions. Each step prepends a single word
obtained by concatenating two already available words. The word values
are the semantics of the nodes, never stored as literal instructions. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Grammar
open Action (rep inv)
set_option Elab.async false

inductive Grows {α : Type} (s : List (List α)) : Nat → List (List α) → Prop where
  | refl : Grows s 0 s
  | cat {n t a b} : Grows s n t → a ∈ t → b ∈ t → Grows s (n+1) ((a++b)::t)

def Cost {α : Type} (s : List (List α)) (n : Nat) (w : List α) : Prop :=
  ∃ k t, Grows s k t ∧ k ≤ n ∧ w ∈ t

variable {α β : Type} {s t r : List (List α)} {n m : Nat} {a b : List α}

theorem Grows.sub (h : Grows s n t) : s ⊆ t := by
  induction h with
  | refl => exact List.Subset.refl _
  | cat _ _ _ ih => exact fun _ p => List.mem_cons_of_mem _ (ih p)

theorem Grows.chain (h : Grows s n t) (g : Grows t m r) : Grows s (n+m) r := by
  induction g with
  | refl => exact h
  | cat _ a b ih => exact ih.cat a b

theorem Grows.move (h : Grows s n t) (e : s ⊆ r) :
    ∃ v, Grows r n v ∧ t ⊆ v := by
  induction h with
  | refl => exact ⟨_,refl,e⟩
  | cat _ a b ih =>
    obtain ⟨v,f,g⟩ := ih
    exact ⟨_,f.cat (g a) (g b),List.cons_subset_cons _ g⟩

theorem Grows.images (h : Grows s n t) (f : α → List β) :
    Grows (s.map (List.flatMap f)) n (t.map (List.flatMap f)) := by
  induction h with
  | refl => exact refl
  | cat _ a b ih =>
    rw [List.map_cons,List.flatMap_append]
    exact ih.cat (List.mem_map_of_mem a) (List.mem_map_of_mem b)

theorem stored (e : a ∈ s) : Cost s 0 a := ⟨_,_,.refl,Nat.le_refl _,e⟩

theorem Cost.raise (p : Cost s n a) (e : n≤m) : Cost s m a := by
  obtain ⟨k,u,h,l,f⟩ := p
  exact ⟨k,u,h,Nat.le_trans l e,f⟩

theorem Cost.move (p : Cost s n a) (e : s ⊆ t) : Cost t n a := by
  obtain ⟨k,u,h,l,f⟩ := p
  obtain ⟨v,g,i⟩ := h.move e
  exact ⟨k,v,g,l,i f⟩

theorem Cost.share (p : Cost s n a) (q : ∀ t, s ⊆ t → a ∈ t → Cost t m b) :
    Cost s (n+m) b := by
  obtain ⟨k,u,h,l,f⟩ := p
  obtain ⟨j,v,g,r,e⟩ := q u h.sub f
  exact ⟨_,_,h.chain g,Nat.add_le_add l r,e⟩

theorem Cost.pair (p : Cost s n a) (q : Cost s m b) :
    Cost s (n+m+1) (a++b) := by
  rw [Nat.add_assoc]
  refine p.share fun _ i u => (q.move i).share fun _ j v => ?_
  exact ⟨_,_,Grows.refl.cat (j u) v,Nat.le_refl _,List.mem_cons_self⟩

theorem Cost.images (p : Cost s n a) (f : α → List β) :
    Cost (s.map (List.flatMap f)) n (a.flatMap f) := by
  obtain ⟨k,u,h,l,e⟩ := p
  exact ⟨_,_,h.images f,l,List.mem_map_of_mem e⟩

theorem Cost.rebase (p : Cost s n a) (q : ∀ v ∈ s, Cost t m v) :
    Cost t (s.length*m+n) a := by
  have aux (r : List (List α)) (g : ∀ v ∈ r, Cost t m v) :
      ∃ k u, Grows t k u ∧ k≤r.length*m ∧ r ⊆ u := by
    induction r with
    | nil => exact ⟨_,_,.refl,Nat.zero_le _,List.nil_subset _⟩
    | cons v r ih =>
      obtain ⟨k,u,h,l,e⟩ := ih fun x z => g x (List.mem_cons_of_mem _ z)
      obtain ⟨j,w,b,c,d⟩ := (g v List.mem_cons_self).move h.sub
      rw [List.length_cons,Nat.succ_mul]
      exact ⟨_,_,h.chain b,Nat.add_le_add l c,List.cons_subset.mpr
        ⟨d,fun _ z => b.sub (e z)⟩⟩
  obtain ⟨k,u,h,l,e⟩ := aux s q
  obtain ⟨j,w,b,c,d⟩ := p.move e
  exact ⟨_,_,h.chain b,Nat.add_le_add l c,d⟩

theorem spelled (z : [] ∈ s) (f : ∀ i : α, [i] ∈ s) (w : List α) :
    Cost s w.length w := by
  induction w with
  | nil => exact stored z
  | cons x w ih =>
    have e := (stored (f x)).pair ih
    rw [Nat.zero_add] at e
    exact e

def digits : List Tape := [[],[0],[1],[2],[3],[4]]
def bits : List (List Bool) := [[],[false],[true]]

abbrev Cheap (n : Nat) (w : Tape) := Cost digits n w

theorem spell (w : Tape) : Cheap w.length w :=
  spelled (by decide) (by decide) w

theorem slot (w : List Bool) : Cost bits w.length w :=
  spelled (by decide) (by decide) w

variable {Γ : List Tape} {u v : Tape}

theorem Cheap.subst (p : Cheap n u) {f : Digit → Tape} (q : ∀ d, (f d).length≤100) :
    Cheap (600+n) (u.flatMap f) := by
  have b : ∀ w ∈ digits.map (List.flatMap f), Cheap 100 w := by
    intro w h
    apply (spell w).raise
    simp only [digits,List.map_cons,List.map_nil,List.flatMap_nil,List.flatMap_singleton,
      List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    all_goals exact q _
  have r := (p.images f).rebase b
  rw [List.length_map,show digits.length*100=600 by decide] at r
  exact r

theorem Cost.repeat (p : Cost Γ n u) (z : []∈Γ) (k : Nat) :
    Cost Γ (n+k) (rep u k) := by
  refine p.share fun _ i a => ?_
  induction k with
  | zero => exact stored (i z)
  | succ k ih =>
    have e := (stored a).pair ih
    rw [Nat.zero_add] at e
    exact e

theorem Cost.inverse (p : Cost Γ n u) (z : []∈Γ) (h : Nat) :
    Cost Γ (n+10*h) (inv h u) := by
  refine p.share fun _ i a => ?_
  induction h with
  | zero => exact stored (i z)
  | succ h ih =>
    have pow : 5^(h+1)-1=(5^h-1)*5+4 := by
      rw [Nat.pow_succ]
      have := Nat.pow_pos (n:=h) (show 0<5 by decide)
      omega
    rw [inv,pow,rep.add,rep.mul,←inv]
    exact ((ih.repeat (i z) 5).pair ((stored a).repeat (i z) 4)).raise (by omega)

theorem Cost.comm (p : Cost Γ n u) (q : Cost Γ m v) (z : []∈Γ) (h : Nat) :
    Cost Γ (n+m+20*h+3) (Branch.comm h u v) := by
  rw [show n+m+20*h+3=n+(m+(20*h+3)) by omega]
  refine p.share fun _ i a => (q.move i).share fun _ j b => ?_
  have f := stored (j a)
  have g := stored b
  have r := j (i z)
  exact (((f.pair g).pair (f.inverse r h)).pair (g.inverse r h)).raise (by omega)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Grammar
