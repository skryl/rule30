import Rule30.TrackChimeDividerAlarm

/-! Finite alphabets without a cardinality library. A witness is a
list containing every value, with no cardinality or uniqueness claim. -/
namespace Rule30.TrackChime.Fabric
set_option Elab.async false
set_option maxHeartbeats 400000

class Small (α : Type) : Prop where
  cover : ∃xs : List α,∀a,a ∈ xs

variable {α β : Type}

theorem onto [Small α] (f : α → β) (p : ∀b,∃a,f a=b) : Small β := by
  obtain ⟨xs,h⟩ := Small.cover (α:=α)
  refine ⟨xs.map f,fun b => ?_⟩
  obtain ⟨a,rfl⟩ := p b
  exact List.mem_map.mpr ⟨a,h a,rfl⟩

instance : Small Bool := ⟨[false,true],by decide +revert⟩
instance : Small Unit := ⟨[()],by intro a;cases a;simp⟩
instance (n : Nat) : Small (Fin n) :=
  ⟨List.ofFn (fun i : Fin n => i),fun a => List.mem_ofFn.mpr ⟨a,rfl⟩⟩

instance [Small α] : Small (Option α) := by
  obtain ⟨xs,h⟩ := Small.cover (α:=α)
  refine ⟨none::xs.map some,fun a => ?_⟩
  cases a with
  | none => simp
  | some a => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,h a,rfl⟩)

instance [Small α] [Small β] : Small (α × β) := by
  obtain ⟨xs,h⟩ := Small.cover (α:=α)
  obtain ⟨ys,g⟩ := Small.cover (α:=β)
  refine ⟨xs.flatMap (fun x => ys.map (fun y => (x,y))),fun z => ?_⟩
  exact List.mem_flatMap.mpr ⟨z.1,h _,List.mem_map.mpr ⟨z.2,g _,rfl⟩⟩

instance [Small α] [Small β] : Small (Sum α β) := by
  obtain ⟨xs,h⟩ := Small.cover (α:=α)
  obtain ⟨ys,g⟩ := Small.cover (α:=β)
  refine ⟨xs.map Sum.inl++ys.map Sum.inr,fun z => ?_⟩
  cases z with
  | inl a => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,h a,rfl⟩))
  | inr b => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨b,g b,rfl⟩))

instance vectorSmall (n : Nat) (a : Fin n → Type) [h : ∀i,Small (a i)] :
    Small (∀i,a i) := by
  induction n with
  | zero =>
    exact onto (fun (_ : Unit) (i : Fin 0) => (i.elim0 : a i))
      (fun f => ⟨(),by funext i;exact i.elim0⟩)
  | succ n ih =>
    letI : Small (∀i : Fin n,a i.succ) := ih (fun i => a i.succ)
    refine onto (fun z : a 0 × (∀i : Fin n,a i.succ) => Fin.cases (motive:=a) z.1 z.2) ?_
    intro f
    exact ⟨(f 0,fun i => f i.succ),by funext i;cases i using Fin.cases <;> rfl⟩

end Rule30.TrackChime.Fabric
