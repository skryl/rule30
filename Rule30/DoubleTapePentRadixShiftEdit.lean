import Rule30.DoubleTapePentRadixShiftSimulation
import Rule30.DoubleTapePentRadixTripleStart

/-! Two independent writes after the data have passed. We retain
the entire time history, with only the indicated single cells
changed on the indicated ticks. No window crossing either edit
can produce an additional alarm. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
open Pair (bits)
open Seven (Seen)

def full : Data := (true,true)

def edit (x : Row) (b c : Bool) (t : Nat) :=
  if t<66389 then run x t
  else if t<68430 then run (putB x b) (t-66389)
  else run (putBC x b c) (t-68430)

def resumed (x : Row) (b c : Bool) := run (putBC x b c) 1107

theorem before {x : Row} {b c : Bool} {t : Nat} (h : t<66389) : edit x b c t=run x t :=
  if_pos h

theorem after (x : Row) (b c : Bool) (s : Nat) :
    edit x b c (period+s)=run (resumed x b c) s := by
  rw [edit,if_neg (by unfold period;omega),if_neg (by unfold period;omega),
    show period+s-68430=1107+s by unfold period;omega,run_add _ 1107]
  rfl

variable {x : Row} {p : Schedule} {b c : Bool} {t : Nat}

theorem Installed.first (s : Installed x p full) :
    Visit x (bits true true false) (p.data 0) (Station.deck p.operations 1) := s.visit 0

theorem Installed.resumed (s : Installed x p full) (b c : Bool) :
    Station.Ready (Shift.resumed x b c) p.operations 1 (bits true b c) :=
  (s.first.both b c).2

theorem Installed.quiet0 (s : Installed x p full) (l : t<period) : ¬found x t := by
  intro h
  obtain ⟨k,e,g⟩ := (Station.Ready.vertical s _).mp h
  cases k with
  | zero => exact (by decide : base full≠4) g
  | succ k => unfold anchor period at *;omega

theorem Installed.early (s : Installed x p full) (l : t<period)
    (h : Seen (edit x b c) t) : False := by
  by_cases u : t+18080≤66389
  · apply s.quiet0 l
    intro i e
    have r := h i e
    rwa [before (by omega)] at r
  by_cases e : anchor 1≤t+17745
  · let v := anchor 1-t
    have w : t+v=anchor 1 := by unfold v anchor;omega
    have y : 0<v := by unfold v anchor;omega
    have z := s.resumed b c
    apply conflict (label (bits true b c)) (d:=v) y
    · intro r
      rw [←h _ (by omega),←Nat.add_assoc,w,anchor,Nat.mul_one,Nat.add_assoc,Shift.after]
      exact Station.Ready.hears z 0 _ (by omega)
    intro q
    rw [←h _ (by omega),show t+(v-63)=period+902 by unfold anchor at w;omega,Shift.after]
    exact (Station.Ready.round z).blank
  have z : anchor 0≤t ∧ t≤anchor 0+51791 ∧ t+326<66389 := by
    unfold anchor period at *
    omega
  have y := sync (label (base full)) (t-anchor 0) (by
    intro r
    have a := h (319+r.val) (by omega)
    rw [before (by omega)] at a
    have w := Station.Ready.hears s 0 (t-anchor 0+(319+r.val)) (by omega)
    rw [←Nat.add_assoc,Nat.add_sub_of_le z.1] at w
    exact w.symm.trans a)
  exact (by decide : base full≠4) (distinct _ _ y.2)

theorem Installed.earlySpatial (s : Installed x p full) (l : t<period)
    (f : detector.fires (edit x b c t)) : False := by
  rw [edit] at f
  split at f
  · exact s.quiet0 l (confirmed f)
  split at f
  · have g := (s.first.forceB b).finish
    rw [←run_add] at g
    have q : Station.Ready (run (putB x b) 3148) p.operations 1 _ := g
    exact q.before (by decide) (by unfold period at l;omega : t-66389<3148) (confirmed f)
  exact Station.Ready.before (s.resumed b c) (by decide)
    (by unfold period at l;omega : t-68430<1107) (confirmed f)

def later (p : Schedule) (b c : Bool) (r : Nat) :=
  state (Station.maps p.operations) 1 (bits true b c) r

theorem Installed.edits (s : Installed x p full) (b c : Bool) (t : Nat) :
    (Seen (edit x b c) t ↔ ∃r,t=anchor (1+r) ∧ later p b c r=4) ∧
    (detector.fires (edit x b c t) ↔ ∃r,t=anchor (1+r) ∧ later p b c r=4) := by
  by_cases l : t<period
  · have w : ¬∃r,t=anchor (1+r) ∧ later p b c r=4 := by
      rintro ⟨r,e,_⟩
      unfold anchor period at *
      omega
    exact ⟨iff_of_false (s.early l) w,iff_of_false (s.earlySpatial l) w⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  have v : Seen (edit x b c) (period+u) ↔ found (Shift.resumed x b c) u := by
    simp only [Seen,found,Nat.add_assoc,Shift.after]
  have e : (∃r,u=anchor r ∧ later p b c r=4) ↔
      ∃r,period+u=anchor (1+r) ∧ later p b c r=4 := by
    apply exists_congr
    intro r
    rw [anchor,anchor,Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_left_cancel_iff]
  rw [v,Shift.after]
  exact ⟨(Station.Ready.vertical (s.resumed b c) u).trans e,
    (Station.Ready.spatial (s.resumed b c) u).trans e⟩

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
