import Rule30.TagRelayStockAlarm

/-! A late intervention on a single turn. The proof keeps the original
history before the edit, including detector windows that cross the edit. -/
namespace Rule30.TagRelay.Stock
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Serial (finalDetector finalConfirmed)

def edit (x : Row) (k d : Nat) (z : Row) (t : Nat) :=
  if t<period*k+d then run x t else run z (t-(period*k+d))

structure Change (x : Row) (p : Script) (n : Nat) (i : Value)
    (k d : Nat) (z : Row) (s : Nat → Value) : Prop where
  setup : Ready x p n 0 i
  within : k<n
  range : 965<d ∧ d<period
  old : ∀j,j≤k → s j=value p i j
  future : ∀j,k+1≤j → j<n → s (j+1)=(p j).step (s j)
  crossed : Ready (run z (period-d)) p n (k+1) (s (k+1))
  shadow : ∀u,u≤period-d → run z u sensor=run (run x (period*k+d)) u sensor

variable {x z : Row} {p : Script} {i : Value} {k d n j t : Nat} {s : Nat → Value}

theorem edit.after (x : Row) (k d : Nat) (z : Row) (u : Nat) :
    edit x k d z (period*k+d+u)=run z u := by
  rw [edit,if_neg (by omega),Nat.add_sub_cancel_left]

theorem edit.post (x z : Row) (h : period*k+d≤t) (u : Nat) :
    edit x k d z (t+u)=run (edit x k d z t) u := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_assoc,after,after,run_add]

theorem Change.pre (h : Change x p n i k d z s) (l : t≤period*(k+1)) :
    edit x k d z t sensor=run x t sensor := by
  by_cases a : t<period*k+d
  · rw [edit,if_pos a]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt a)
  rw [edit.after,run_add,h.shadow _ (by unfold period at *;omega)]

theorem Change.stage (h : Change x p n i k d z s) (l : j≤n) :
    Ready (edit x k d z (period*j)) p n j (s j) := by
  have a := h.range
  induction j with
  | zero =>
    rw [edit,if_pos (by unfold period at *;omega),h.old _ (by omega)]
    exact h.setup
  | succ j ih =>
    rcases Nat.lt_trichotomy j k with b|rfl|b
    · rw [edit,if_pos (by unfold period at *;omega),h.old _ (by omega)]
      exact h.setup.atTurn l
    · rw [show period*(j+1)=period*j+d+(period-d) by unfold period at *;omega,edit.after]
      exact h.crossed
    rw [Nat.mul_succ,edit.post _ _ (by unfold period at *;omega),h.future _ (by omega) (by omega)]
    exact (ih (by omega)).advance (by omega)

theorem Change.history (h : Change x p n i k d z s) : History p n (edit x k d z) s where
  stage _ l := h.stage l
  launch m _ := by
    have a := h.range
    by_cases b : m≤k
    · rw [edit,if_pos (by unfold period at *;omega),edit,
        if_pos (by unfold period at *;omega),run_add]
    exact edit.post _ _ (by unfold period at *;omega) _
  column m _ u c := by
    have a := h.range
    have v := h.within
    by_cases b : m≤k
    · rw [h.pre (by unfold period at *;omega),edit,if_pos (by unfold period at *;omega),run_add]
    rw [edit.post _ _ (by unfold period at *;omega)]

theorem Change.spatial (h : Change x p n i k d z s) (t : Nat) :
    detector.fires (edit x k d z t) ↔ marked n s t := by
  refine ⟨?_,h.history.shows⟩
  intro b
  by_cases e : t<period*k+d
  · rw [edit,if_pos e] at b
    obtain ⟨j,l,rfl,w⟩ := (h.setup.spatial _).mp b
    have a := h.range
    exact ⟨j,l,rfl,(h.old _ (by unfold anchor period at *;omega)).trans w⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
  rw [edit.after] at b
  apply (h.history.vertical _).mp
  intro m l
  rw [Nat.add_assoc,edit.after]
  exact confirmed b m l

theorem Change.finalSpatial (h : Change x p n i k d z s) (t : Nat) :
    finalDetector.fires (edit x k d z t) ↔ t=anchor n ∧ s n=4 := by
  constructor
  · intro b
    by_cases e : t<period*k+d
    · rw [edit,if_pos e] at b
      have a := h.range
      have l := h.within
      have v := ((h.setup.finalSpatial _).mp b).1
      unfold anchor period at *
      omega
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
    rw [edit.after] at b
    apply (h.history.finalVertical _).mp
    intro m l
    rw [Nat.add_assoc,edit.after]
    exact finalConfirmed b m l
  rintro ⟨rfl,e⟩
  exact h.history.release e

end Rule30.TagRelay.Stock
