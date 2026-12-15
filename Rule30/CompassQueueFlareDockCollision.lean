import Rule30.CompassQueueFlareDockRun
import Rule30.CompassQueueFlareLateSource

/-! A concrete limit of the common-station construction.
The equal physical launch rows have different parsed tails and
opposite answers to a later source question. Even an arbitrary
predicate on the entire future row cannot separate them. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dock.Collision
open Pulse (Word)
open CTS (initial next)
open Focus.Path (state elapsed live)
open Late (program target)

def input (b : Bool) := [b,false]
def count (b : Bool) := if b then 385 else 3
def tape (b : Bool) := if b then [false,true] else [false]

variable (b : Bool)
def machine := Dock.board target (input b) 1 (count b)
def reader := Dock.clock target (input b) 1 (count b)
def reached := run (machine b) (2*count b)
def source := state program (input b) 1

theorem running : live program (input b) 1 := by
  intro i l
  rw [show i=0 by omega]
  unfold CTS.halted
  cases b <;> decide

theorem duration : elapsed program (input b) 1=count b := by cases b <;> decide

theorem parsed :
    (reader b).State (source b) (count b) ∧
      (reader b).parse ((reader b).row (count b)) 3 (tape b)=true ∧
      ¬Prefix.alarm.eventually (machine b) := by
  obtain ⟨a,g,_,h⟩ := Dock.read (p:=target) (running b) (duration b) rfl
  have e : (state target.prog (input b) 1).tape=tape b := by cases b <;> rfl
  rw [e] at g
  exact ⟨a,g,fun z => (by unfold Plan.Target.marked;cases b <;>
    decide : ¬target.marked (state target.prog (input b) 1)) (h.mp z)⟩

theorem identical : run (machine false) 6=run (machine true) 770 :=
  (Dock.shared (p:=target) (running false) (duration false) (running true)
    (duration true) rfl).mpr (by decide)

theorem bounded (p : Plan.Target) (w : Word) (k n : Nat) :
    ∃ r,∀ i>r,Dock.board p w k n i=false := by
  refine ⟨site 0+↑(Focus.Path.size p.prog k n)+offset (gap p w k n),?_⟩
  intro i l
  rw [Dock.board,extra,east]
  exact Focus.Path.last p.prog w k n _ (by omega)

theorem rewind {x y : Row} {s t : Nat} (a : ∃ r,∀ i>r,x i=false)
    (b : ∃ r,∀ i>r,y i=false) (e : run x (s+t)=run y t) : run x s=y := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,g⟩ := b
  rw [run_add] at e
  apply Classical.byContradiction
  intro z
  refine run_ne_of_bounded z (r:=max (i+↑s) j) ?_ t e
  intro k l
  have d := (Pulse.dark h s).2 (k-↑s) (by omega)
  rw [Ruler.frame,Int.sub_add_cancel] at d
  exact d.trans (g k (by omega)).symm

theorem overlap : run (machine true) 764=machine false :=
  rewind (s:=764) (t:=6) (bounded ..) (bounded ..) identical.symm

theorem after (t : Nat) : run (machine false) (6+t)=run (machine true) (770+t) := by
  rw [run_add,run_add,identical]

theorem future : Halts next target.marked (source b) ↔ b=true := by
  cases b
  · exact iff_of_false (Late.runOff 1 [false] (by simp)) Bool.false_ne_true
  exact iff_of_true ⟨2,by unfold Plan.Target.marked;decide⟩ rfl

theorem conflict (d : Row → Prop) :
    ¬∀ c, Halts next target.marked (source c) ↔ ∃ t,d (run (reached c) t) := by
  intro h
  have a := (h true).mp ((future true).mpr rfl)
  have e : reached false=reached true := identical
  rw [←e] at a
  exact Bool.false_ne_true ((future false).mp ((h false).mpr a))

theorem deadline (d : Row → Prop) (silent : ∀ t,¬d (run (machine false) t)) (u : Nat)
    (h : d (run (machine true) u)) : u<764 := by
  by_cases g : u<764
  · exact g
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt g)
  rw [run_add,overlap] at h
  exact False.elim (silent _ h)

theorem incompatible (d : Detector) (s : Simulation (@next target.prog) target.marked d)
    (h : s.Rel (source false) (reached false)) (g : s.Rel (source true) (reached true)) :
    False := by
  apply conflict d.fires
  intro a
  cases a
  · exact s.correct h
  exact s.correct g

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dock.Collision
