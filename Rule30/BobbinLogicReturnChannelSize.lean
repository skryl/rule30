import Rule30.BobbinLogicReturnChannelGrid

/-! Translate the five-history and 25-history witnesses into lower
bounds on any finite list of valid phases. Repeated entries in the
list are allowed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Channel
open Action (act)
set_option Elab.async false

def holds (xs : List Tape) (u : Tape) := stable (fun s => s∈xs) u

variable {u v s : Tape} {xs ys : List Tape}

theorem count (a : xs.Nodup) (b : xs⊆ys) : xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨e,h⟩ := List.nodup_cons.mp a
    have k := b (List.mem_cons_self ..)
    have z : xs⊆ys.erase x := by
      intro i hi
      have t : i≠x := fun g => e (g ▸ hi)
      exact (List.mem_erase_of_ne t).mpr (b (List.mem_cons_of_mem _ hi))
    have q := ih h z
    have r : 0<ys.length := by cases ys <;> simp_all
    rw [List.length_erase_of_mem k] at q
    rw [List.length_cons]
    omega

theorem bound {α : Type} (is : List α) (a : is.Nodup) (f : α → Tape)
    (e : ∀i,f i∈xs) (b : ∀i j,f i=f j → i=j) : is.length≤xs.length := by
  have k : (is.map f).Nodup :=
    List.Pairwise.map f (fun i j h r => h (b i j r)) a
  have m : is.map f⊆xs := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact e j
  simpa using count k m

theorem small (a : holds xs u) (b : s∈xs) (h : act u s≠s) : 5≤xs.length := by
  obtain ⟨f,e,g⟩ := move a b h
  exact bound [0,1,2,3,4] (by decide) f e g

def cells : List (Digit × Digit) :=
  [0,1,2,3,4].flatMap fun x => [0,1,2,3,4].map fun y => (x,y)

theorem wide (a : holds xs u) (b : holds xs v) (c : s∈xs)
    (h : act (u++v) s≠act (v++u) s) : 25≤xs.length := by
  obtain ⟨f,e,g⟩ := switch a b c h
  exact bound cells (by decide +kernel) (fun i => f i.1 i.2)
    (fun _ => e _ _) (fun _ _ r => Prod.ext (g _ _ _ _ r).1 (g _ _ _ _ r).2)

theorem constant (a : holds xs u) (b : s∈xs) (e : xs.length<5) : act u s=s :=
  Classical.byContradiction (fun h => Nat.not_lt_of_le (small a b h) e)

theorem commute (a : holds xs u) (b : holds xs v) (c : s∈xs)
    (e : xs.length<25) : act (u++v) s=act (v++u) s :=
  Classical.byContradiction (fun h => Nat.not_lt_of_le (wide a b c h) e)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Channel
