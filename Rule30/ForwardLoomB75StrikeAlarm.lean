import Rule30.ForwardLoomB75StrikeStream

namespace Rule30.ForwardLoom.B75.Strike
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

open Meter (slot good distance Schedule)

variable {x : Row} {D : Nat → Nat} {k t : Nat}

theorem span (h : Schedule D) (k : Nat) : 959≤distance D k := by
  obtain ⟨a,b⟩ := h.spacing k
  obtain ⟨w,e⟩ := b
  omega

theorem detects (h : Schedule D) (g : Base x 0) (k : Nat) :
    alarm.fires (drive x D (D k+978)) ↔ good (prior D k) := by
  rw [show D k+978=date D k+959 by unfold date;omega,compared h g k _ (span h k),
    eq_self,true_and]

theorem bounded (h : Schedule D) (g : Base x 0) (k : Nat) (u : t≤date D k)
    (a : alarm.fires (drive x D t)) :
    ∃j,t=D j+978 ∧ good (prior D j) := by
  induction k with
  | zero =>
    rw [preface h x u] at a
    exact False.elim (g.silent _ a)
  | succ k ih =>
    by_cases b : t≤date D k
    · exact ih b
    have p := plus h k
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge b)
    obtain ⟨rfl,q⟩ := (compared h g k d (by omega)).mp a
    exact ⟨k,by unfold date;omega,q⟩

theorem allTicks (h : Schedule D) (g : Base x 0) (t : Nat) :
    alarm.fires (drive x D t) ↔ ∃j,t=D j+978 ∧ good (prior D j) := by
  refine ⟨bounded h g t (floorDate h t),?_⟩
  rintro ⟨k,rfl,a⟩
  exact (detects h g k).mpr a

theorem launchMiss (p : CTS.Program) (m : Nat) (y : Row) :
    ¬good (Spur.Walker.time p m y 0) := by
  rw [Spur.Walker.time,Spur.Walker.hands]
  change ¬TrackClock.accepts ((Rotor.Front.Pair.Compass.Queue.panel p).P*3)
  rw [TrackClock.panelScale]
  unfold TrackClock.accepts
  decide

theorem allWalker {p : CTS.Program} (w : Meter.wide p) (g : Base x 0)
    (m : Nat) (y : Row) (t : Nat) :
    let D := Spur.Walker.time p m y
    alarm.fires (drive x D t) ↔ ∃k,t=D (k+1)+978 ∧ TrackClock.accepts (TrackClock.gap D k) := by
  dsimp only
  rw [allTicks (Meter.aligned w m y) g]
  constructor
  · rintro ⟨j,e,a⟩
    cases j with
    | zero => exact False.elim (launchMiss p m y a)
    | succ k => exact ⟨k,e,a⟩
  rintro ⟨k,e,a⟩
  exact ⟨k+1,e,a⟩

def marked (x : Row) (D : Nat → Nat) (k : Nat) :=
  alarm.fires (drive x D (D (k+1)+978))
def triple (x : Row) (D : Nat → Nat) (k : Nat) :=
  marked x D k ∧ marked x D (k+10) ∧ marked x D (k+20)

theorem triple_iff (h : Schedule D) (g : Base x 0) (k : Nat) :
    triple x D k ↔ TrackClock.hit D k := by
  simp only [triple,marked,detects h g]
  rfl

theorem reports (h : Schedule D) (g : Base x 0) :
    (∃k,triple x D k) ↔ TrackClock.reports D := exists_congr (triple_iff h g)

open DoubleRelay.Bobbin.Track
variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem trackFixed (g : Base x 0) :
    (∃j,triple x (Spur.Walker.time Fixed.source (Fixed.input q s).length
      (Fixed.encoding.row (Fixed.input q s))) j) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (reports (Meter.aligned (p:=Fixed.source) (Meter.shapeWide _) _ _) g).trans
    (TrackClock.fixed q s)

theorem repeated (g : Base x 0) :
    (∃t,∀i,triple x (TrackClock.repeatClock q s) (t+i) ↔ i%40=0) ↔
      Halts (Two.step q) (Two.stopped q) s := by
  simp only [triple_iff (Meter.repeatAligned q s) g]
  exact TrackClock.repeatResult q s

theorem lateStart (g : Base x 0) (i : Nat) :
    (∃j,triple x (fun k => TrackClock.repeatClock q s (i+k)) j) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (reports ((Meter.repeatAligned q s).late i) g).trans (TrackClock.lateStart q s i)

theorem receiver : ∃e : Encoding,∀D,Schedule D → ∀t,
    alarm.fires (drive (e.row []) D t) ↔ ∃j,t=D j+978 ∧ good (prior D j) := by
  obtain ⟨e,g⟩ := stationary
  exact ⟨e,fun _ h => allTicks h g⟩

end Rule30.ForwardLoom.B75.Strike
