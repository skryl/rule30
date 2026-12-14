import Rule30.Quad.Tap

/-!
When the sampled site is one, the whole interface returns in 272 ticks.
The same 27-cell detector checks the complementary value at tick 19.
Every other tick in this interval is free of the detector marker.
-/
namespace Rule30.Quad.Tap
open Compact (AtRead processor plan driver Phase progress)
open Station (Ready)
open Motion (Left)
open ReturnMemory (Out)

variable {x : Row}

theorem Window.enter (w : Window x) :
    Loop.Live (run x 29) (-23) (Adapter.sample (!(x 15))) (driver.run plan) := by
  have i := Adapter.input (j:=1) w.read.1
  rwa [w.read.2,←run_add] at i

theorem Window.depart (w : Window x) :
    Left (run x 46) (-21) plan ∧ Out (run x 46) (-21) (x 15) := by
  have p := processor.execute (v:=plan) w.enter
  change Left (run (run x 29) 17) (-21) plan ∧
    Out (run (run x 29) 17) (-21) (!(!(x 15))) at p
  rwa [←run_add,Bool.not_not] at p

theorem Window.flight (w : Window x) (i : Nat) (hi : i<21) :
    run x (48+10*i) (-20+↑i)=x 15 := by
  obtain ⟨s,r⟩ := w.depart
  unfold plan at s
  rw [show 21=20-i+1+i by omega,ReturnMemory.departing_add] at s
  have m := r.advance s (ReturnMemory.departing_head (Station.head _) _)
  rw [ReturnMemory.departing] at m
  rw [show 48+10*i=46+(10*i+2) by omega,run_add,run_add,
    show -20+(i:Int)= -21+↑i+1 by omega]
  exact m.2.value m.1

theorem Window.ready (w : Window x) : Ready (run x 256) processor (x 15) := by
  have d := w.depart
  have e := d.2.advance (y:=Station.wire processor) (k:=21) d.1 (Station.head processor)
  rw [←run_add] at e
  exact ⟨e.1,e.2⟩

theorem Window.next (w : Window x) (one : x 15=true) : Window (run x 272) := by
  have q := w.ready
  rw [one] at q
  rw [show 272=256+16 by rfl,run_add]
  exact expose q

private theorem edge (w : Window x) (i : Nat) (hi : i<19) :
    Left (run x i) 0 (Motion.code (Adapter.entry (driver.run plan)) (listen.drop i)) :=
  progress w.left (show 0<15 by decide) (Motion.restrict (member w) (read_check _))
    i (Nat.le_of_lt hi)

private theorem early (w : Window x) (i : Nat) (hi : i<19) : ¬Phase (run x i) := by
  let a := Station.prepared processor true 0
  have v := expose a
  have e := Compact.exposing a (16+i) (by omega)
  rw [run_add] at e
  intro p
  apply e
  intro j hj
  rw [show -(j:Int)=0-↑j by omega,edge v i hi,←edge w i hi]
  simpa using p j hj

theorem Window.phase (w : Window x) (t : Nat) (ht : t<272) :
    Phase (run x t) ↔ t=19 := by
  refine ⟨?_,fun e => by rw [e];exact w.read.1.marker⟩
  intro p
  by_cases a : t<19
  · exact (early w t a p).elim
  by_cases e : t=19
  · exact e
  by_cases c : t<29
  · have u := Compact.entering w.read.1 (t-19) (by omega) (by omega)
    rw [←run_add,Nat.add_sub_of_le (by omega)] at u
    exact (u p).elim
  by_cases d : t<46
  · have u := Compact.exiting w.enter (t-29) (by omega)
    rw [←run_add,Nat.add_sub_of_le (by omega)] at u
    exact (u p).elim
  by_cases q : t<256
  · have u := Compact.flying w.depart.1 w.depart.2 ((t-46)/10) ((t-46)%10)
      (by omega) (by omega)
    rw [←run_add,show 46+(10*((t-46)/10)+(t-46)%10)=t by omega] at u
    exact (u p).elim
  have u := Compact.exposing w.ready (t-256) (by omega)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at u
  exact (u p).elim

theorem Window.detector (w : Window x) (t : Nat) (ht : t<272) :
    Compact.alarm.fires (run x t) ↔ t=19 ∧ x 15=false := by
  by_cases e : t=19
  · subst t
    rw [w.report,and_iff_right rfl]
  rw [Compact.fires,w.phase t ht]
  simp [e]

theorem single (w : Window x) (v : Bool) :
    let y := Fresh.assign x 15 v
    run y 19 1=(!v) ∧
    (∀ i<21, run y (48+10*i) (-20+↑i)=v) ∧
    Ready (run y 256) processor v ∧
    (∀ t<272, Compact.alarm.fires (run y t) ↔ t=19 ∧ v=false) := by
  let y := Fresh.assign x 15 v
  have e : y 15=v := by simp [y,Fresh.assign]
  have q : Window y := w.replace (by intro i hi;unfold y;rw [Fresh.assign,if_neg (by omega)])
  exact ⟨q.read.2.trans (congrArg Bool.not e),fun i hi => (q.flight i hi).trans e,
    by rw [←e];exact q.ready,fun t ht => by rw [q.detector t ht,e]⟩

end Rule30.Quad.Tap
