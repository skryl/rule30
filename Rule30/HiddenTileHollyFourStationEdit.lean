import Rule30.HiddenTileHollyFourStationCycle

/-! A one-cell diagnostic affects the stationary alarm after a full
shift. Every tick is accounted for, including windows straddling the
edit. The unedited construction itself needs no interventions. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Station
open Recurrent (frame frame_add)
open Fir (view)
open Hub (replace)

variable {x y : Row} {i : Value} {t k : Nat}

theorem Round.editedExit (g : Round x i false y) :
    Packet (view (run (patch x) 1768) 1734) (endTape false y)
      (routeOut (next false (edited i))) := by
  have a := Ring.switched (op:=false) (y:=back false y) g.ring
  have e : switch (mount x)=view (patch x) 2550 := by
    funext j
    simp only [switch,patch,mount,view,replace,
      show (2550:Int)+21=2571 by decide,show (2550:Int)+j=2571 ↔ j=21 by omega]
  rw [e,adjusted,(routed false (edited i)).1] at a
  have b : frame (view (patch x) 2550) (Ring.cost false+28)=
      view (run (patch x) 1768) 1734 := by
    rw [show Ring.cost false=108 by decide]
    funext j;rw [frame,Fir.view_run,view,view];congr 1 <;> omega
  rw [←b,frame_add]
  exact emit (routed false (edited i)).2 a

theorem Round.sameAfterPatch (g : Round x i false y) (l : t≤5525) :
    run (patch x) t sensor=run (run x 64012) t sensor := by
  by_cases q : t≤1768
  · apply light_cone
    intro j _ b
    rw [patch,replace,if_neg (by unfold sensor at b;omega)]
  have u : Packet (view (run x 65780) 1734) (endTape false y)
      (routeOut (next false i)) := g.landed
  have h := behind (afterGate false) (y:=y) g.editedExit u
    (t:=t-1768) (j:= -2584) (by rw [afterCost];simp;omega) (by rw [afterCost];decide)
  rw [Fir.view_run,Fir.view_run,←run_add,←run_add,view,view,
      show 1768+(t-1768)=t by omega,show 65780+(t-1768)=64012+t by omega,
      show (1734:Int)+(-2584)=sensor by rfl,run_add x 64012 t] at h
  exact h

def editTime (k : Nat) := period*(3*k)+64012
def restart (k : Nat) := period*(3*k+1)
def changed (x : Row) (k t : Nat) : Row :=
  if t<editTime k then run x t else run (intervention x (3*k)) (t-editTime k)
def observed (x : Row) (k t : Nat) :=
  ∀u,u<18080 → changed x k (t+u) sensor=beat 0 u

theorem resumed (x : Row) (l : restart k≤t) :
    changed x k t=run (run (intervention x (3*k)) 5525) (t-restart k) := by
  unfold restart period at l
  rw [changed,if_neg (by unfold editTime period;omega),←run_add]
  rw [show t-editTime k=5525+(t-restart k) by unfold editTime restart period;omega]

theorem Ready.untilRestart (g : Ready x repeatN 0 0) (l : t<restart k) :
    changed x k t sensor=run x t sensor := by
  rw [changed]
  split
  · rfl
  next h =>
    have r : Round (orbit x (3*k)) (state (maps repeatN) 0 0 (3*k)) false
        (deck repeatN (0+3*k+1)) := (g.after (3*k)).round
    have a := r.sameAfterPatch (t:=t-editTime k) (by
      unfold restart period at l
      unfold editTime period;omega)
    rw [intervention,a,orbit,←run_add,←run_add]
    rw [show period*(3*k)+(64012+(t-editTime k))=t by unfold editTime at *;omega]

theorem Ready.difference (g : Ready x repeatN 0 0) (k t : Nat) :
    changed x k t sensor≠run x t sensor ↔ ∃r,t=mark (3*k+2+r) := by
  by_cases h : t<restart k
  · rw [g.untilRestart h]
    unfold restart period at h
    simp only [ne_eq,not_true_eq_false,false_iff]
    rintro ⟨r,z⟩
    unfold mark period at z;omega
  let u := t-restart k
  have v : t=restart k+u := by unfold u;omega
  have b := g.after (3*k+1)
  rw [(cycle 0 k).2.1,←Nat.add_assoc] at b
  have a := (g.broken k).compare b u
  have e : (decide (state (maps repeatN) (0+3*k+1) 2 (u/period)≠4)≠
        decide (state (maps repeatN) (0+3*k+1) 3 (u/period)≠4)) ↔
        1≤u/period := by
    rw [decide_eq_true (survives _ _)]
    simp [atRest];exact Nat.pos_iff_ne_zero.symm
  rw [e,orbit,←run_add x,show period*(3*k+1)+u=t from v.symm] at a
  rw [resumed _ (Nat.le_of_not_gt h),a]
  unfold restart period at v
  unfold mark period
  constructor
  · intro z;exact ⟨u/69537-1,by omega⟩
  rintro ⟨r,b⟩
  omega

theorem Ready.editAlarm (g : Ready x repeatN 0 0) (k t : Nat) :
    (observed x k t ↔ ∃r,t=anchor (3*k+2+r)) ∧
    (detector.fires (changed x k t) ↔ ∃r,t=anchor (3*k+2+r)) := by
  by_cases h : t<restart k
  · have neg : ¬observed x k t := by
      intro f
      apply (g.clock t).2.1
      intro u l
      have same : changed x k (t+u) sensor=run x (t+u) sensor := by
        apply Decidable.byContradiction;intro w
        obtain ⟨r,a⟩ := (g.difference k _).mp w
        unfold mark period at a
        unfold restart period at h
        omega
      rw [←same];exact f u l
    have neg2 : ¬detector.fires (changed x k t) := by
      rw [changed]
      split
      · exact (g.clock t).2.2
      next z =>
        intro fired
        have a := confirmed fired
        apply neg;intro u l
        rw [changed,if_neg (by omega),show t+u-editTime k=t-editTime k+u by omega]
        exact a u l
    have no : ¬∃r,t=anchor (3*k+2+r) := by
      rintro ⟨r,b⟩
      unfold anchor period at b
      unfold restart period at h
      omega
    simp [neg,neg2,no]
  have l := Nat.le_of_not_gt h
  have obs : observed x k t ↔ found (run (intervention x (3*k)) 5525) (t-restart k) := by
    unfold observed found
    have e (u : Nat) := resumed (k:=k) x (t:=t+u) (by omega)
    simp only [e,
      show ∀u,t+u-restart k=t-restart k+u from fun u => by omega]
  rw [obs,resumed _ l,(g.broken k).vertical,(g.broken k).spatial]
  simp only [atRest,and_self]
  constructor
  · rintro ⟨r,a,b⟩
    refine ⟨r-1,?_⟩
    unfold anchor restart period at *
    omega
  rintro ⟨r,a⟩
  refine ⟨r+1,?_,by omega⟩
  unfold anchor restart period at *
  omega

end Rule30.HiddenTile.Holly.Home.Four.Station
