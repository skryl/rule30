import Rule30.CompassGrowthCounterStopCode

/-!
A simulation with a single fixed detector. The invariant includes
agreement of the entire live half-row, the absolute orbit and the
decoded two-counter configuration. The quiet interval covers every
ordinary tick, including waits between instructions.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop
open Ruler (frame add)
open Two (Config)

def epoch (x y : Nat) := time (layout (x+y)) y (beginAt (layout (x+y)) x)
def elapsed (x y : Nat) (p : Visit) := time (layout (x+y)) y p-epoch x y

structure On (x y : Nat) (p : Visit) (z : Row) : Prop where
  valid : Valid (layout (x+y)) y p
  start : epoch x y≤time (layout (x+y)) y p
  orbit : z=run (seed x y) (elapsed x y p)
  rays : ∀ i≥(layout (x+y)).aux 0,
    view (x+y) (elapsed x y p) z i=row (layout (x+y)) y p i

theorem present (x y : Nat) {p : Visit} (h : Valid (layout (x+y)) y p)
    (a : epoch x y≤time (layout (x+y)) y p) :
    On x y p (run (seed x y) (elapsed x y p)) := by
  refine ⟨h,a,rfl,?_⟩
  intro i hi
  rw [retained x y _ i hi,row,←add,row,elapsed]
  unfold epoch at a ⊢
  rw [Nat.add_sub_of_le a]

theorem On.live {x y j s : Nat} {o : Bool} {z : Row} (h : On x y (.move j o s) z) :
    let q := layout (x+y)
    let p := Visit.move j o s
    let u := view (x+y) (elapsed x y p) z
    read q u=report q y p ∧ delayFrom q u=cost q y p ∧
      (exit q u=true ↔ next q y p=.stop) ∧
      frame u 1 (q.ray 0)=(u (q.ray 0) ^^ u (q.ray 0+2)) :=
  observe _ _ h.valid h.rays

theorem bounded (x y : Nat) {p : Visit} (h : Valid (layout (x+y)) y p)
    (b : odd y=true) : elapsed x y p<alarm (x+y) := by
  have t := time_bound _ _ h b
  have f : time (layout (x+y)) y .stop=epoch x y+2*y+1 := stop_time _ _ _ rfl
  unfold elapsed alarm
  omega

theorem On.advance {x y : Nat} {p : Visit} {z : Row} (h : On x y p z) (a : Active p) :
    let q := layout (x+y)
    let u := cost q y p
    0<u ∧ On x y (next q y p) (run z u) ∧ ∀ i<u, ¬detector.fires (run z i) := by
  let q := layout (x+y)
  obtain ⟨pos,f,_⟩ := Stop.advance q y h.valid a
  have start : epoch x y≤time q y p := h.start
  have lo : epoch x y≤time q y (next q y p) := by omega
  have e : elapsed x y p+cost q y p=elapsed x y (next q y p) := by
    change time q y p-epoch x y+cost q y p=time q y (next q y p)-epoch x y
    omega
  have b := fresh q y h.valid
  refine ⟨pos,?_,?_⟩
  · rw [h.orbit,←run_add,e]
    exact present _ _ b lo
  intro i hi
  rw [h.orbit,←run_add]
  cases g : odd y
  · exact fun hit => quiet x y g ⟨_,hit⟩
  have z := bounded x y b g
  exact (signal x y g).2 _ (by change i<cost q y p at hi;omega)

def Rel (c : Config PC) (z : Row) : Prop :=
  ∃ x y p, On x y p z ∧ c=report (layout (x+y)) y p

def simulation : Two.Realizes program detector where
  Rel := Rel
  finish := by
    rintro _ z ⟨x,y,p,h,rfl⟩ g
    have a := (stopped _ _ p).mp g
    have b : odd y=true := by
      cases p with
      | move _ _ _ => exact False.elim (a True.intro)
      | stop => exact h.valid
    refine ⟨alarm (x+y)-elapsed x y p,?_⟩
    rw [h.orbit,←run_add,Nat.add_sub_of_le (Nat.le_of_lt (bounded x y h.valid b))]
    exact (signal x y b).1
  advance := by
    rintro _ z ⟨x,y,p,h,rfl⟩ g
    have a : Active p := by
      cases p with
      | move _ _ _ => exact True.intro
      | stop => exact False.elim (g rfl)
    obtain ⟨b,f,k⟩ := h.advance a
    exact ⟨_,b,⟨x,y,_,f,(instruction _ _ h.valid).symm⟩,k⟩

theorem prepared (x y : Nat) : simulation.Rel (initial x y) (code.row (Growth.input x y)) := by
  let q := layout (x+y)
  let p := beginAt q x
  have h := installed q y x rfl
  rw [encoded]
  refine ⟨x,y,p,?_,h.2.symm⟩
  have u : On x y p (run (seed x y) (elapsed x y p)) := present x y h.1 (Nat.le_refl _)
  rw [show elapsed x y p=0 from Nat.sub_self _,run] at u
  exact u

theorem correct (x y : Nat) :
    Halts (Two.step program) (Two.stopped program) (initial x y) ↔
      detector.eventually (code.row (Growth.input x y)) :=
  simulation.correct (prepared x y)

theorem classification (x y : Nat) :
    Halts (Two.step program) (Two.stopped program) (initial x y) ↔ y%2=1 := by
  rw [correct,encoded,detector_iff]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop
