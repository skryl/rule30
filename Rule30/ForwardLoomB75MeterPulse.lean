import Rule30.ForwardLoomB75MeterCompare

namespace Rule30.ForwardLoom.B75.Meter
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

/- Pulse times are measured in individual Rule 30 ticks. Only these rows
   are modified, and then only at the one site. All earlier evolution and
   the entire open interval between successive edits use run. -/

def distance (D : Nat → Nat) (k : Nat) := D (k+1)-D k

structure Schedule (D : Nat → Nat) : Prop where
  aligned : ∀k,524288 ∣ D k
  later : ∀k,D k<D (k+1)

def visit (x : Row) (D : Nat → Nat) : Nat → Row
  | 0 => run x (D 0)
  | k+1 => run (setPin (visit x D k) true) (distance D k)

def answered (x : Row) (D : Nat → Nat) (k : Nat) :=
  hit (run (setPin (visit x D (k+1)) true) 1)

variable {x : Row} {D : Nat → Nat} {m : Slot}

theorem Schedule.spacing (h : Schedule D) (k : Nat) :
    0<distance D k ∧ 524288 ∣ distance D k :=
  ⟨Nat.sub_pos_of_lt (h.later k),Nat.dvd_sub (h.aligned _) (h.aligned _)⟩

theorem Schedule.ready (h : Schedule D) (g : Ready x (slot 0)) (k : Nat) :
    ∃m,Ready (visit x D k) m := by
  induction k with
  | zero =>
    rw [visit]
    obtain ⟨n,e⟩ := h.aligned 0
    rw [e]
    exact ⟨slot n,g.wait n⟩
  | succ k ih =>
    obtain ⟨m,a⟩ := ih
    exact ⟨_,(a.gap _ (h.spacing k).1 (h.spacing k).2).1⟩

theorem Schedule.single (h : Schedule D) (g : Ready x (slot 0)) (k : Nat) :
    visit x D k (-3)=true ∧ setPin (visit x D k) true (-3)=false ∧
      ∀j : Int,j≠ -3 → setPin (visit x D k) true j=visit x D k j := by
  obtain ⟨_,a⟩ := h.ready g k
  exact ⟨a.pins.1,rfl,a.pins.2.2⟩

theorem Schedule.compared (h : Schedule D) (g : Ready x (slot 0)) (k : Nat) :
    (visit x D (k+1) 6=true ↔ good (distance D k)) ∧
    (answered x D k ↔ good (distance D k)) := by
  obtain ⟨_,a⟩ := h.ready g k
  exact (a.gap _ (h.spacing k).1 (h.spacing k).2).2

theorem Ready.pass (h : Ready x m) :
    ¬hit (run x 1) := by
  have e := h.sensor false
  rw [h.pins.2.1] at e
  intro q
  exact Bool.false_ne_true (e.mp q).1

theorem Schedule.quiet (h : Schedule D) (g : Ready x (slot 0)) (k d : Nat)
    (u : 0<d) (a : 524288 ∣ d) (_b : d<distance D k) :
    ¬hit (run (setPin (visit x D k) true) (d+1)) := by
  obtain ⟨_,e⟩ := h.ready g k
  rw [run_add]
  exact (e.gap d u a).1.pass

theorem Schedule.before (_h : Schedule D) (g : Ready x (slot 0)) (d : Nat)
    (a : 524288 ∣ d) (_b : d<D 0) :
    ¬hit (run x (d+1)) := by
  obtain ⟨k,rfl⟩ := a
  rw [run_add]
  exact (g.wait k).pass

theorem receiver :
    ∃e : Encoding,∀D,Schedule D → ∀k,
      (visit (e.row []) D (k+1) 6=true ↔ good (distance D k)) ∧
      (answered (e.row []) D k ↔ good (distance D k)) := by
  obtain ⟨e,g⟩ := stationary
  exact ⟨e,fun _ h => h.compared g⟩

end Rule30.ForwardLoom.B75.Meter
