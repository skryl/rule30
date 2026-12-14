import Rule30.Quad.TapHistory

/-!
Start the clock one tick before the detector. At that instant site 1
is zero for every carrier. Both outcomes return the fixed left data
through site 1. The entire upper word starting at site 2 is free.
-/
namespace Rule30.Quad.Parity
open Compact (AtRead processor plan driver Phase)
open Station (Ready)
open Motion (Left)
open ReturnMemory (Out)
open Center.Masks (zeroes zeroes_bit)
open Center.Cycle (Member)
open Center.Reverse (word short)

def introBits := Motion.words 34 0x3e017fff5 0x1f000000
def wire := Motion.code (Adapter.entry (driver.run plan)) [(true,false)]

structure Window (x : Row) : Prop where
  left : Left x 0 wire
  low : x 1=false

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem checked (b : Bool) :
    ReturnMemory.outgoing b &&& Motion.scan 13 (zeroes 13 0) introBits =
      ReturnMemory.outgoing b := by decide +revert +kernel

variable {x : Row} {b : Bool}

theorem expose (h : Ready x processor b) : Window (run x 34) := by
  have a := h.left
  rw [←Station.fixed] at a
  have p : Left x 0 (Motion.code wire introBits) := a
  have m := p.execute (by decide : 0<13) (Motion.restrict h.data (checked b))
  have z : Member (run x 34) 0 13 (zeroes 13 0) := m.2
  have e : (word (run x 34) (0+1) 13).testBit 0=run x 34 1 := by
    simpa using Center.word_bit (run x 34) (0+1) (show 0<13 by decide)
  rw [Member,zeroes_bit (by decide) (short _ _ _),e] at z
  exact ⟨m.1,by simpa using z⟩

theorem Window.first (w : Window x) : x 0=true := w.left.head

theorem Window.read (w : Window x) : AtRead (run x 1) ∧ run x 1 1=(!(x 2)) := by
  have p := w.left
  unfold wire at p
  constructor
  · exact p.next (fun e => False.elim (Bool.false_ne_true (e.symm.trans w.first)))
  change localRule (x 0) (x 1) (x 2)=_
  rw [localRule,w.first,w.low]
  simp

theorem Window.enter (w : Window x) :
    Loop.Live (run x 11) (-23) (Adapter.sample (!(x 2))) (driver.run plan) := by
  have p := Adapter.input (j:=1) w.read.1
  rwa [w.read.2,←run_add] at p

theorem Window.depart (w : Window x) :
    Left (run x 28) (-21) plan ∧ Out (run x 28) (-21) (x 2) := by
  have p := processor.execute (v:=plan) w.enter
  change Left (run (run x 11) 17) (-21) plan ∧
    Out (run (run x 11) 17) (-21) (!(!(x 2))) at p
  rwa [←run_add,Bool.not_not] at p

theorem Window.ready (w : Window x) : Ready (run x 238) processor (x 2) := by
  have d := w.depart
  have e := d.2.advance (y:=Station.wire processor) (k:=21) d.1 (Station.head processor)
  rw [←run_add] at e
  exact ⟨e.1,e.2⟩

theorem Window.next (w : Window x) : Window (run x 272) := by
  rw [show 272=238+34 by rfl,run_add]
  exact expose w.ready

theorem Window.flight (w : Window x) (i : Nat) (hi : i<21) :
    run x (30+10*i) (-20+↑i)=x 2 := by
  obtain ⟨s,r⟩ := w.depart
  unfold plan at s
  rw [show 21=20-i+1+i by omega,ReturnMemory.departing_add] at s
  have m := r.advance s (ReturnMemory.departing_head (Station.head _) _)
  rw [ReturnMemory.departing] at m
  rw [show 30+10*i=28+(10*i+2) by omega,run_add,run_add,
    show -20+(i:Int)= -21+↑i+1 by omega]
  exact m.2.value m.1

theorem Window.phase (w : Window x) (t : Nat) (ht : t<272) :
    Phase (run x t) ↔ t=1 := by
  refine ⟨?_,fun e => by rw [e];exact w.read.1.marker⟩
  intro p
  by_cases a : t=0
  · subst t
    have off : x 0=false := p 0 (by decide)
    rw [w.first] at off
    contradiction
  by_cases e : t=1
  · exact e
  by_cases c : t<11
  · have u := Compact.entering w.read.1 (t-1) (by omega) (by omega)
    rw [←run_add,Nat.add_sub_of_le (by omega)] at u
    exact (u p).elim
  by_cases d : t<28
  · have u := Compact.exiting w.enter (t-11) (by omega)
    rw [←run_add,Nat.add_sub_of_le (by omega)] at u
    exact (u p).elim
  by_cases q : t<238
  · have u := Compact.flying w.depart.1 w.depart.2 ((t-28)/10) ((t-28)%10)
      (by omega) (by omega)
    rw [←run_add,show 28+(10*((t-28)/10)+(t-28)%10)=t by omega] at u
    exact (u p).elim
  have u := Compact.exposing w.ready (t-238) (by omega)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at u
  exact (u p).elim

theorem Window.detector (w : Window x) (t : Nat) (ht : t<272) :
    Compact.alarm.fires (run x t) ↔ t=1 ∧ x 2=false := by
  rw [Compact.fires,w.phase t ht]
  by_cases e : t=1
  · subst t
    rw [w.read.2]
    simp
  simp [e]

end Rule30.Quad.Parity
