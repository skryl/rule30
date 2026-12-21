import Rule30.ComplexityRouteData

/-! Select one possible midpoint by executing all candidates in order.
The path to the midpoint is unique when it exists. -/
namespace Rule30.Complexity.Uniform.Route
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 6000000
set_option maxRecDepth 9500
set_option Elab.async false
variable {α : Type} {n d : Nat}

theorem nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j a b l e
  have r := congrArg Fin.val e
  rw [List.getElem_finRange,List.getElem_finRange] at r
  exact Nat.ne_of_lt l r

theorem member (b : Fin n) : b∈List.finRange n := by
  exact List.mem_iff_getElem.mpr ⟨b.val,by simpa using b.isLt,by rw [List.getElem_finRange];rfl⟩

theorem width {β : Type} (f : β → Plan α) (s : ∀i,(f i).length=d)
    (l : List β) : (l.flatMap f).length=l.length*d := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,s,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

variable (v : α → Bool) (p : Fin n → Plan α)

theorem skip (l : List (Fin n)) (i : Cell)
    (h : ∀y∈l, ∀j,execute v (p y) j=j) :
    execute v (l.flatMap p) i=i := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,join,h a (by simp)]
    exact ih fun y g=>h y (List.mem_cons_of_mem _ g)

theorem one (b : Fin n) (l : List (Fin n)) (nd : l.Nodup) (mem : b∈l) (i : Cell)
    (h : ∀y,y≠b → ∀j,execute v (p y) j=j) :
    execute v (l.flatMap p) i=execute v (p b) i := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    rw [List.flatMap_cons,join]
    by_cases e : a=b
    · subst a
      exact skip v p l _ fun y j => h y (by rintro rfl;exact nd.1 j)
    rw [h a e]
    exact ih nd.2 ((List.mem_cons.mp mem).resolve_left (Ne.symm e))

variable (m : Drive) (f : Fin n → Option (Fin n))

theorem choose (a : Option (Fin n)) (z : Fin n)
    (h : ∀y i,execute v (p y) i=flip m (decide (a=some y) && decide (f y=some z)) i)
    (i : Cell) :
    execute v ((List.finRange n).flatMap p) i=flip m (decide (a.bind f=some z)) i := by
  cases a with
  | none =>
    exact skip v p _ _ (fun y _ j=> by rw [h];rfl)
  | some b =>
    rw [one v p b _ (nodup _) (member b) i,h]
    · simp
    intro y n j
    rw [h,decide_eq_false (by simpa using Ne.symm n : some b≠some y)]
    rfl

end Rule30.Complexity.Uniform.Route
