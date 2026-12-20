import Rule30.BobbinLogicReturnBroadcastSource

/-! An explicit specification for the result of an unsorted installation.
Only the reference computation calls merge sort. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Broadcast
set_option Elab.async false

def sort (xs : List Event) := xs.mergeSort fun a b => decide (a.date≤b.date)
def distinct (xs : List Event) := xs.Pairwise (fun a b => a.date≠b.date)
def value (xs : List Event) := (sort xs).foldl write 0
def latest (xs : List Event) := (sort xs).getLast?.getD ⟨0,false,[]⟩

variable {xs : List Event}

theorem perm (xs : List Event) : xs.Perm (sort xs) :=
  (List.mergeSort_perm ..).symm

theorem sorted (d : distinct xs) : ordered (sort xs) := by
  have a : (sort xs).Pairwise (fun a b => decide (a.date≤b.date)=true) := by
    apply List.sorted_mergeSort
    · intro i j k
      simp only [decide_eq_true_eq]
      exact Nat.le_trans
    intro i j
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    exact Nat.le_total _ _
  have b : distinct (sort xs) :=
    (List.Perm.pairwise_iff (fun x => Ne.symm x) (perm xs)).mp d
  exact (a.and b).imp (fun ⟨h,k⟩ => Nat.lt_of_le_of_ne (of_decide_eq_true h) k)

def keyed (e : Event) := {e with code:=Race.Merge.key e.code}
def install (xs : List Event) := literal (xs.map keyed)

theorem execute (d : distinct xs) (g : xs≠[]) :
    ∃t, stamp (install xs) (time (latest xs))≤t ∧
      Fifo.read (install xs) t=Scale.start (latest xs).code (value xs) := by
  have o := sorted d
  have p := perm xs
  unfold latest value
  cases h : sort xs with
  | nil => rw [h] at p; exact (g (List.perm_nil.mp p)).elim
  | cons e ys =>
    rw [h] at p o
    have j : ordered (keyed e::ys.map keyed) :=
      ((List.pairwise_map (l:=e::ys) (f:=keyed)).mpr o)
    have b : endEvent (keyed e) (ys.map keyed)=keyed (endEvent e ys) :=
      List.getLast_map (l:=e::ys) (f:=keyed) (by simp)
    have r := binary j (p.map keyed) (u:=(endEvent e ys).code) (by rw [b];rfl)
    rw [b,←List.map_cons,List.foldl_map] at r
    rw [List.getLast?_eq_getLast (by simp),Option.getD_some]
    exact r

theorem decides (d : distinct xs) (g : xs≠[]) :
    (∃t,HiddenTile.Ivy.Fifo.line source (install xs) t=[]) ↔
      drains (Scale.start (latest xs).code (value xs)) := by
  obtain ⟨t,_,h⟩ := execute d g
  rw [Duet.rest _ t,h]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Broadcast
