import Rule30.HiddenTileAshClock

/-! Unbounded rearming. On the silent orbit any chosen later
return still accepts a single selector flip. This produces an
ordinary occupied Queue job. A second edit at either resulting
contact restores every oscillator sample. -/
namespace Rule30.HiddenTile.Ash
open Mast (flip)
open Alder (change)

def broke (r : Nat → Row) (t : Nat) :=
  period≤t ∧ r t station≠r (t-period) station
def first (r : Nat → Row) (t : Nat) :=
  broke r t ∧ ∀ i<t,¬broke r i
def splice (x : Row) (k : Nat) (r : Nat → Row) := fun t =>
  if t<period*k then run x t else r (t-period*k)

variable {x : Row} {p s b : Bool} {r : Nat → Row} {k : Nat}

theorem Ready.repeat (g : Ready p x) (e : (p && x 0)=x 0) (t : Nat) :
    run x (period+t) station=run x t station := by
  have h := g.course.next
  rw [e] at h
  exact h.equal g.course _

theorem Ready.after (g : Ready p x) (e : (p && x 0)=x 0) (k : Nat) :
    run x (period*k) 0=x 0 := by
  cases k with
  | zero => rfl
  | succ k => exact (g.future k).trans e

theorem quiet (g : Ready p x) (e : (p && x 0)=x 0) (t : Nat) : ¬broke (run x) t := by
  rintro ⟨q,h⟩
  exact h (by simpa only [Nat.add_sub_of_le q] using g.repeat e (t-period))

theorem splice_same (g : Ready p x) (e : (p && x 0)=x 0)
    (h : Course p r (x 0)) (k t : Nat) :
    splice x k r t station=run x t station := by
  rw [splice]
  split
  · rfl
  have a := (g.again k).course
  rw [g.after e] at a
  rw [h.equal a,←run_add,Nat.add_sub_of_le (by omega)]

theorem splice_changed (g : Ready p x) (e : (p && x 0)=x 0)
    (h : Course p r b) (v : b≠x 0) {t : Nat} (l : t<period*k+period) :
    splice x k r t station≠run x t station ↔
      t=period*k+13004 ∨ t=period*k+13006 ∨ t=period*k+13008 := by
  rw [splice]
  split
  · simp only [ne_eq,not_true_eq_false,false_iff];omega
  have a := (g.again k).course
  rw [g.after e] at a
  have z := h.diff a (t:=t-period*k) (by omega)
  rw [←run_add,Nat.add_sub_of_le (by omega),and_iff_left v] at z
  rw [z]
  unfold gap
  omega

theorem splice_first (g : Ready p x) (e : (p && x 0)=x 0)
    (h : Course p r b) (v : b≠x 0) (l : 0<k) :
    first (splice x k r) (period*k+13004) := by
  have low : period≤period*k := Nat.le_mul_of_pos_right _ l
  have f (t : Nat) (a : t≤period*k+13004) (u : period≤t) :
      splice x k r (t-period) station=run x t station := by
    rw [splice,if_pos (by unfold period at *;omega),←g.repeat e,
      Nat.add_sub_of_le u]
  have z (t : Nat) (a : t≤period*k+13004) :=
    splice_changed (k:=k) (t:=t) g e h v (by unfold period at *;omega)
  refine ⟨⟨by omega,?_⟩,?_⟩
  · rw [f _ (by omega) (by omega),z _ (by omega)]
    exact .inl rfl
  rintro i hi ⟨u,d⟩
  rw [f _ (by omega) u,z _ (by omega)] at d
  omega

def chosen (p : Bool) (k : Nat) := flip (run (start p false) (period*k)) 0
def wake (p : Bool) (k : Nat) := change (start p false) (period*k) 0

theorem idle (p : Bool) : Ready p (start p false) ∧ (p && start p false 0)=start p false 0 :=
  ⟨(initialized ..).1,by rw [(initialized p false).2,Bool.and_false]⟩

theorem activated (p : Bool) (k : Nat) : Ready p (chosen p k) ∧ chosen p k 0=true := by
  obtain ⟨g,e⟩ := idle p
  constructor
  · intro i hi
    rw [chosen,Mast.flip,if_neg (by omega)]
    exact g.again k i hi
  rw [chosen,Mast.flip,if_pos rfl,g.after e,(initialized p false).2]
  rfl

theorem idle_tests (p : Bool) (k : Nat) :
    Spruce.Window (tape (run (start p false) (period*k))) false ∧
    ¬Cedar.occupied (tape (run (start p false) (period*k))) ∧
    ¬broke (run (start p false)) k := by
  obtain ⟨g,e⟩ := idle p
  have h := (g.again k).window
  rw [g.after e,(initialized p false).2] at h
  exact ⟨h,by rw [(Cedar.transcript h 0).2.2.2.2.2];decide,quiet g e k⟩

theorem wakes (p : Bool) (l : 0<k) :
    Spruce.Window (tape (chosen p k)) true ∧ Cedar.occupied (tape (chosen p k)) ∧
    first (wake p k) (period*k+13004) ∧
    ∀t,splice (start p false) k (writer (chosen p k)) t station=run (start p false) t station ∧
      splice (start p false) k (child (chosen p k)) t station=run (start p false) t station := by
  obtain ⟨g,e⟩ := idle p
  obtain ⟨a,v⟩ := activated p k
  have w := a.window
  rw [v] at w
  refine ⟨w,a.occupied.mpr v,?_,?_⟩
  · have z := splice_first g e a.course (by rw [v,(initialized p false).2];decide) l
    exact z
  intro t
  constructor
  · apply splice_same g e
    rw [(initialized p false).2]
    exact a.writer v
  apply splice_same g e
  rw [(initialized p false).2]
  exact a.child v

end Rule30.HiddenTile.Ash
