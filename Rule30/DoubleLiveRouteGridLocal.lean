import Rule30.DoubleLiveRouteGridLag

/-!
The complete return rule uses a window logarithmic in the label
count. The horizon affects only the numerical lag table. The
observer needs no unbounded history or auxiliary control state.
-/
namespace Rule30.Two.Grid

def radius (m : Nat) := 64*span m
def Same (m : Nat) (z w : Row) :=
  ∀ i : Int, -(radius m : Int)≤i → i≤(radius m : Int) → z i=w i

variable {m h : Nat} {z w : Row}

theorem Same.at_tick (a : Same m z w) (t : Nat) (i : Int)
    (l : -(radius m : Int)≤i-t) (r : i+t≤(radius m : Int)) :
    run z t i=run w t i := by
  induction t generalizing i with
  | zero => exact a i (by omega) (by omega)
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega) (by omega),
      ih _ (by omega) (by omega),ih _ (by omega) (by omega)]

theorem Same.signal (a : Same m z w) {i : Nat} (l : i<span m) :
    Grid.signal z i=Grid.signal w i :=
  a.at_tick _ _ (by unfold radius;omega) (by unfold radius;omega)

theorem Same.pc (a : Same m z w) : Grid.pc m z=Grid.pc m w :=
  number_congr (fun _ l => a.signal (by unfold span;omega))

theorem Same.result (a : Same m z w) {d : Nat} (h : d<6) :
    Grid.result m z d=Grid.result m w d :=
  number_congr (fun _ l => a.signal (lane_small h l))

private theorem select_congr (v u : Nat → Nat) (b : ∀ i∈List.range 6, v i=u i) :
    select v=select u := by
  have aux (xs : List Nat) (f : ∀ i∈xs, i∈List.range 6) :
      xs.find? (fun i => decide (0<v i))=
      xs.find? (fun i => decide (0<u i)) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.find?_cons,b _ (f i (by simp)),ih (by intro j g;exact f j (by simp [g]))]
  rw [select,select,aux _ (fun _ l => l)]
  cases e : (List.range 6).find? (fun i => decide (0<u i)) with
  | none => rfl
  | some i => simp [b i (List.mem_of_find?_eq_some e)]

theorem Same.choice (a : Same m z w) : Grid.choice m z=Grid.choice m w :=
  select_congr _ _ (fun _ g => a.result (List.mem_range.mp g))

theorem Same.lag (a : Same m z w) (h : Nat) : Grid.lag m h z=Grid.lag m h w := by
  rw [Grid.lag,Grid.lag,a.pc,a.choice]

theorem Same.tests (a : Same m z w) : z (-59)=w (-59) ∧ z (-123)=w (-123) :=
  ⟨a _ (by unfold radius span;omega) (by omega),
    a _ (by unfold radius span;omega) (by omega)⟩

theorem Same.halt (a : Same m z w) :
    Halve.alarm.fires (run z 187) ↔ Halve.alarm.fires (run w 187) := by
  apply forall_congr'
  intro i
  have l : i.val<67 := i.isLt
  have u : Halve.alarm.start = -64 := rfl
  rw [u,a.at_tick _ _ (by unfold radius span;omega) (by unfold radius span;omega)]

end Rule30.Two.Grid
