import Rule30.CompassGrowthCounterStopSim

/-!
The source halt occurs just after 2Y transfer instructions when
the auxiliary digit is low. On either input class, the very ray
driving the stationary contact is read again at that final test.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop
open Ruler (frame)

def visit (x y k : Nat) := iterateSource (next (layout (x+y)) y)
  (beginAt (layout (x+y)) x) k
def config (x y k : Nat) := iterateSource (Two.step program) (initial x y) k

theorem successor {α : Type} (f : α → α) (s : α) (k : Nat) :
    iterateSource f s (k+1)=f (iterateSource f s k) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (f s)

theorem traces (x y k : Nat) :
    let q := layout (x+y)
    let p := visit x y k
    Valid q y p ∧ epoch x y≤time q y p ∧ report q y p=config x y k := by
  let q := layout (x+y)
  induction k with
  | zero =>
    have a := installed q y x rfl
    exact ⟨a.1,Nat.le_refl _,a.2⟩
  | succ k ih =>
    obtain ⟨h,b,e⟩ := ih
    have a : time q y (visit x y k)≤time q y (next q y (visit x y k)) := by
      by_cases u : Active (visit x y k)
      · rw [←(advance q y h u).2.1];exact Nat.le_add_right _ _
      cases w : visit x y k with
      | stop => exact Nat.le_refl _
      | move j o s => rw [w] at u;exact False.elim (u True.intro)
    have w : visit x y (k+1)=next q y (visit x y k) := successor ..
    have z : config x y (k+1)=Two.step program (config x y k) := successor ..
    rw [w,z,←e]
    exact ⟨fresh _ _ h,Nat.le_trans b a,instruction _ _ h⟩

theorem loop (x y k : Nat) :
    let q := layout (x+y)
    let p := visit x y k
    let t := elapsed x y p
    let z := run (code.row (Growth.input x y)) t
    On x y p z ∧ report q y p=config x y k ∧
      (Active p → read q (view (x+y) t z)=config x y k ∧
        0<delayFrom q (view (x+y) t z) ∧
        ∀ i<delayFrom q (view (x+y) t z), ¬detector.fires (run z i)) := by
  obtain ⟨h,b,e⟩ := traces x y k
  have a := present x y h b
  rw [encoded]
  refine ⟨a,e,?_⟩
  intro u
  have m := a.advance u
  rw [←e]
  cases w : visit x y k with
  | stop => rw [w] at u;cases u
  | move j o s =>
    rw [w] at a m
    rw [a.live.1,a.live.2.1]
    exact ⟨rfl,m.1,m.2.2⟩

theorem early (x y k : Nat) (h : k≤2*y) :
    let q := layout (x+y)
    visit x y k=.move 0 false (q.start 0+2*x+k) ∧ elapsed x y (visit x y k)=k := by
  let q := layout (x+y)
  have f : q.finish 0=q.start 0+2*(x+y) := q.size 0
  have a : visit x y k=.move 0 false (q.start 0+2*x+k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show visit x y (k+1)=next q y (visit x y k) from successor ..,
        ih (by omega),next,if_neg (by omega)]
      rfl
  refine ⟨a,?_⟩
  change time q y (visit x y k)-time q y (beginAt q x)=k
  rw [a,time,beginAt,time]
  omega

theorem first_halt (x y : Nat) (b : odd y=true) :
    config x y (2*y+1)=⟨.stop,x+y,0⟩ ∧
      elapsed x y (visit x y (2*y+1))=2*y+1 ∧
      ∀ k<2*y+1, ¬Two.stopped program (config x y k) := by
  let q := layout (x+y)
  have e : visit x y (2*y+1)=.stop := ends q y x rfl b
  rw [←(traces x y (2*y+1)).2.2,e,elapsed,stop_time _ _ _ rfl]
  refine ⟨rfl,by unfold epoch;omega,?_⟩
  intro k hk
  rw [←(traces x y k).2.2,(early x y k (by omega)).1,stopped]
  exact fun h => h True.intro

theorem no_halt (x y : Nat) (b : odd y=false) (k : Nat) :
    ¬Two.stopped program (config x y k) := by
  rw [←(traces x y k).2.2,stopped]
  exact fun h => h (forever (layout (x+y)) y x rfl b k)

theorem final_test (x y : Nat) :
    let q := layout (x+y)
    let z := code.row (Growth.input x y)
    let u := view (x+y) (2*y) (run z (2*y))
    Live q u false (q.finish 0) ∧
      u (q.aux 0)=z (Queue.Flare.terminal (x+y)) ∧
      u (q.aux 0)=(!odd y) ∧
      read q u=⟨.test false (odd y),x+y,0⟩ ∧
      exit q u=odd y ∧ (detector.eventually z ↔ exit q u=true) := by
  let q := layout (x+y)
  have f : q.finish 0=q.start 0+2*(x+y) := q.size 0
  have a := (loop x y (2*y)).1
  obtain ⟨b,e⟩ := early x y (2*y) (Nat.le_refl _)
  change visit x y (2*y)=.move 0 false (q.start 0+2*x+2*y) at b
  rw [show q.start 0+2*x+2*y=q.finish 0 by omega] at b
  rw [e,b] at a
  have t := a.rays
  rw [←b,e] at t
  rw [b] at t
  let z := code.row (Growth.input x y)
  let u := view (x+y) (2*y) (run z (2*y))
  have au : u (q.aux 0)=(!odd y) :=
    (t _ (Int.le_refl _)).trans (selector q y a.valid)
  have g := gate q y a.valid
  have r : q.aux 0<q.ray 0 := q.d.tape.decreasing (Nat.lt_succ_self _)
  have j : Live q u false (q.finish 0) := by
    change ∀ i≥q.aux 0, u i=row q y (.move 0 false (q.finish 0)) i at t
    exact g.transfer (fun i hi => t i (by omega))
  have c : exit q u=odd y := by
    rw [exit,j.2.1,j.2.2.1,au]
    simp
  refine ⟨j,au.trans (by rw [encoded,shared]),au,?_,c,?_⟩
  · change read q u=_
    rw [read,live_read q j,au,j.2.1]
    have m : odd (q.finish 0-q.start 0)=false := decide_eq_false (by omega)
    simp [state,m,show odd 0=false by rfl,show (q.finish 0-q.start 0)/2=x+y by omega]
  change detector.eventually z ↔ exit q u=true
  rw [c,odd,decide_eq_true_iff,show z=seed x y from encoded x y,detector_iff]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop
