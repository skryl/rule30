import Rule30.CompassGrowthCounterWaveMask

/-!
Downstream stationary detection for the same two-counter program.
The marker is used after 2Y instructions. The detector is quiet
before the resulting write, and remains silent on every even Y.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop.Wave
open Two (Config)

variable (x y : Nat)

def arrival := delay x y+alarm (station x y)

theorem signal (b : odd y=true) :
    detector.fires (run (seed x y) (arrival x y)) ∧
      ∀ t<arrival x y, ¬detector.fires (run (seed x y) t) := by
  have a := (armed x y).sent ((received x y).trans (by rw [b];rfl))
  rw [←(restored x y).1] at a
  have f := Queue.Flare.first.shift a (fun t ht h =>
    safe x y (Nat.le_of_lt ht) ((fires _).mpr h))
  exact ⟨(fires _).mpr f.1,fun t ht h => f.2 t ht ((fires _).mp h)⟩

theorem quiet (b : odd y=false) : ¬detector.eventually (seed x y) := by
  rintro ⟨t,h⟩
  by_cases u : t≤delay x y
  · exact safe x y u h
  rw [show t=delay x y+(t-delay x y) by omega,run_add,(restored x y).1] at h
  exact (armed x y).silent ((received x y).trans (by rw [b];rfl)) ⟨_,(fires _).mp h⟩

theorem detector_iff : detector.eventually (seed x y) ↔ y%2=1 := by
  cases b : odd y
  · exact iff_of_false (quiet x y b) (of_decide_eq_false b)
  exact iff_of_true ⟨_,(signal x y b).1⟩ (of_decide_eq_true b)

theorem duration : 2*y+1≤delay x y ∧ delay x y<arrival x y ∧
    arrival x y=209*delay x y+26 := by
  unfold arrival alarm station delay lag
  omega

structure On (x y : Nat) (p : Visit) (z : Row) : Prop where
  valid : Valid (layout (x+y)) y p
  start : epoch x y≤time (layout (x+y)) y p
  orbit : z=run (seed x y) (elapsed x y p)

theorem On.live {x y j s : Nat} {o : Bool} {z : Row} (h : On x y (.move j o s) z) :
    let q := layout (x+y)
    let p := Visit.move j o s
    let u := sense q (view x y (elapsed x y p) z)
    read q u=report q y p ∧ delayFrom q u=cost q y p ∧
      (exit q u=true ↔ next q y p=.stop) ∧
      Ruler.frame u 1 (q.ray 0)=(u (q.ray 0) ^^ u (q.ray 0+2)) := by
  rw [h.orbit]
  exact observe _ _ h.valid (aligned x y h.start)

theorem bounded {p : Visit} (h : Valid (layout (x+y)) y p) (b : odd y=true) :
    elapsed x y p≤delay x y := by
  have t := time_bound _ _ h b
  have f : time (layout (x+y)) y .stop=epoch x y+2*y+1 := stop_time _ _ _ rfl
  have a := (duration x y).1
  unfold elapsed
  omega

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
    have u := Nat.le_trans (bounded x y h.valid b) (Nat.le_of_lt (duration x y).2.1)
    refine ⟨arrival x y-elapsed x y p,?_⟩
    rw [h.orbit,←run_add,Nat.add_sub_of_le u]
    exact (signal x y b).1
  advance := by
    rintro _ z ⟨x,y,p,h,rfl⟩ g
    let q := layout (x+y)
    have a : Active p := by
      cases p with
      | move _ _ _ => exact True.intro
      | stop => exact False.elim (g rfl)
    obtain ⟨pos,f,_⟩ := Stop.advance q y h.valid a
    have start : epoch x y≤time q y p := h.start
    have lo : epoch x y≤time q y (next q y p) := by omega
    have e : elapsed x y p+cost q y p=elapsed x y (next q y p) := by
      change time q y p-epoch x y+cost q y p=time q y (next q y p)-epoch x y
      omega
    have b := fresh q y h.valid
    refine ⟨_,pos,⟨x,y,_,⟨b,lo,?_⟩,(instruction _ _ h.valid).symm⟩,?_⟩
    · rw [h.orbit,←run_add,e]
    intro i hi
    rw [h.orbit,←run_add]
    cases m : odd y
    · exact fun hit => quiet x y m ⟨_,hit⟩
    have u := bounded x y b m
    exact safe x y (by omega)

theorem prepared :
    simulation.Rel (initial x y) (code.row (Growth.input x y)) := by
  let q := layout (x+y)
  let p := beginAt q x
  have h := installed q y x rfl
  rw [encoded]
  refine ⟨x,y,p,⟨h.1,Nat.le_refl _,?_⟩,h.2.symm⟩
  rw [show elapsed x y p=0 from Nat.sub_self _,run]

theorem correct :
    Halts (Two.step program) (Two.stopped program) (initial x y) ↔
      detector.eventually (code.row (Growth.input x y)) :=
  simulation.correct (prepared x y)

theorem loop (k : Nat) :
    let q := layout (x+y)
    let p := visit x y k
    let t := elapsed x y p
    let z := run (code.row (Growth.input x y)) t
    On x y p z ∧ report q y p=config x y k ∧
      (Active p → read q (sense q (view x y t z))=config x y k ∧
        delayFrom q (sense q (view x y t z))=cost q y p ∧ 0<cost q y p) := by
  obtain ⟨h,b,e⟩ := traces x y k
  have a : On x y (visit x y k) (run (seed x y) (elapsed x y (visit x y k))) :=
    ⟨h,b,rfl⟩
  rw [encoded]
  refine ⟨a,e,?_⟩
  intro u
  have m := (Stop.advance _ _ h u).1
  rw [←e]
  cases w : visit x y k with
  | stop => rw [w] at u;cases u
  | move j o s =>
    rw [w] at a m
    exact ⟨a.live.1,a.live.2.1,m⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop.Wave
