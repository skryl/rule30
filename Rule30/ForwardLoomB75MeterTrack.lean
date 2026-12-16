import Rule30.ForwardLoomB75MeterPulse
import Rule30.TrackClockRepeat

namespace Rule30.ForwardLoom.B75.Meter
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track

def wide (p : CTS.Program) := 15≤(Queue.data p).length

theorem wide8 {p : CTS.Program} (s : p.size=8)
    (a : p.rules ⟨0,p.positive⟩=
      [false,false,true,false,false,false,false,false,false,false,false,false]) :
    wide p := by
  have e := Queue.enough p ⟨0,p.positive⟩
  rw [a] at e
  have b : 1≤(Queue.signals
      [false,false,true,false,false,false,false,false,false,false,false,false]).log2 :=
    (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
  unfold wide
  rw [Queue.length,s]
  omega

theorem shapeWide (P : Word) : wide (Shape.table P) := wide8 rfl rfl
theorem latchWide (P : Word) : wide (Latch.table P) := wide8 rfl rfl

theorem divides {p : CTS.Program} (g : wide p) : 524288 ∣ (Queue.panel p).P := by
  change 2^19 ∣ 2*2^((Queue.data p).length+2-3)*2^4
  rw [←Nat.pow_succ',←Nat.pow_add]
  apply Nat.pow_dvd_pow
  unfold wide at g
  omega

theorem aligned {p : CTS.Program} (g : wide p) (m : Nat) (x : Row) :
    Schedule (Spur.Walker.time p m x) := by
  refine ⟨?_,Spur.Walker.later p m x⟩
  intro k
  rw [Spur.Walker.time]
  exact Nat.dvd_trans (divides g) (Nat.dvd_mul_right _ _)

variable {x : Row} {D : Nat → Nat}

def triple (x : Row) (D : Nat → Nat) (k : Nat) :=
  answered x D k ∧ answered x D (k+10) ∧ answered x D (k+20)

theorem Schedule.triple_iff (h : Schedule D) (g : Ready x (slot 0)) (k : Nat) :
    triple x D k ↔ TrackClock.hit D k := by
  rw [triple,(h.compared g k).2,(h.compared g (k+10)).2,(h.compared g (k+20)).2]
  rfl

theorem Schedule.detect (h : Schedule D) (g : Ready x (slot 0)) :
    (∃k,triple x D k) ↔ TrackClock.reports D :=
  exists_congr (h.triple_iff g)

theorem Schedule.late (h : Schedule D) (i : Nat) :
    Schedule (fun k => D (i+k)) :=
  ⟨fun k => h.aligned (i+k),fun k => h.later (i+k)⟩

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem trackFixed (g : Ready x (slot 0)) :
    (∃j,triple x (Spur.Walker.time Fixed.source (Fixed.input q s).length
      (Fixed.encoding.row (Fixed.input q s))) j) ↔ Halts (Two.step q) (Two.stopped q) s :=
  ((aligned (p:=Fixed.source) (shapeWide _) _ _).detect g).trans (TrackClock.fixed q s)

theorem repeatAligned : Schedule (TrackClock.repeatClock q s) :=
  aligned (latchWide Latch.Script.P) _ _

theorem repeated (g : Ready x (slot 0)) :
    (∃t,∀i,triple x (TrackClock.repeatClock q s) (t+i) ↔ i%40=0) ↔
      Halts (Two.step q) (Two.stopped q) s := by
  simp only [(repeatAligned q s).triple_iff g]
  exact TrackClock.repeatResult q s

theorem lateStart (g : Ready x (slot 0)) (i : Nat) :
    (∃j,triple x (fun k => TrackClock.repeatClock q s (i+k)) j) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (((repeatAligned q s).late i).detect g).trans (TrackClock.lateStart q s i)

theorem sixty (g : Ready x (slot 0)) (i : Nat) :
    (∃j,j<40 ∧ triple x (fun k => TrackClock.repeatClock q s (i+k)) j) ↔
      TrackClock.block (TrackClock.repeatClock q s) i := by
  simp only [((repeatAligned q s).late i).triple_iff g,TrackClock.block,TrackClock.firing]
  constructor
  · rintro ⟨j,l,a⟩
    exact ⟨j+20,by omega,j,rfl,a⟩
  rintro ⟨_,l,j,rfl,a⟩
  exact ⟨j,by omega,a⟩

theorem intermittent (start : Nat → Nat) (later : ∀t,∃i,t≤start i) (g : Ready x (slot 0)) :
    (∃i j,j<40 ∧ triple x (fun k => TrackClock.repeatClock q s (start i+k)) j) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (exists_congr (fun i => sixty q s g (start i))).trans (TrackClock.intermittent q s start later)

end Rule30.ForwardLoom.B75.Meter
