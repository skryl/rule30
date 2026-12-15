import Rule30.CompassBellApertureFiveScript

/-!
Compile arbitrary Boolean formulas for the continuously armed
stationary 01 detector. Every instruction expands independently.
The three possible instructions have one common width and duration.
The left controller is compiled from the expanded instructions.
-/
namespace Rule30.Watched.Control.Motion.Quint

open Pulse.Five (Formula issue)
open Store
open Twelve.Guard (deadline countFor)

variable {α : Type}

def source (f : Formula α) (v : α → Bool) := (f.compile false).map (issue v)
def machine (f : Formula α) (v : α → Bool) := text (source f v)
def row (f : Formula α) (v : α → Bool) := full (machine f v) (symbol 0) []
def count (f : Formula α) := (f.compile false).length
def contact (n : Nat) := 85680*n+90
def report (f : Formula α) := 85680*count f+91

theorem geometry (f : Formula α) (v : α → Bool) :
    width (machine f v)=1536*count f ∧ time (machine f v)=4080*count f := by
  simpa only [machine,source,count,List.length_map] using size (source f v)

theorem arrived (f : Formula α) (v : α → Bool) :
    legal (machine f v) (symbol 0)=true ∧
    Has (result (machine f v) (symbol 0)) (Formula.effect false (f.eval v) 0) := by
  have e := Formula.correct v f false 0
  have b := run_ok (initial_word 0) (source f v)
  change Pulse.Five.perm (source f v) 0=_ at e
  rw [e] at b
  exact b

theorem receipt (f : Formula α) (v : α → Bool) :
    let m := machine f v
    let w := answer m (symbol 0)
    Held w (f.eval v) ∧ Gap (row f v) (contact (count f)) (input probe w) := by
  obtain ⟨a,b⟩ := arrived f v
  have h := b.tag
  have u : ∀ q : Bool, answerBit (Formula.effect false q 0)=q := by decide +kernel
  rw [u] at h
  have e := deliver a h probe
  have d : deadline (time (machine f v))=contact (count f) := by
    rw [(geometry f v).2]
    unfold contact deadline countFor
    omega
  rw [d] at e
  exact e

theorem normal (f : Formula α) (v : α → Bool) :
    run (row f v) (contact (count f)) 2=f.eval v ∧
    if f.eval v then First (row f v) (report f) else ¬alarm.eventually (row f v) := by
  obtain ⟨p,g⟩ := receipt f v
  refine ⟨by rw [g.eq];exact stored _ p,?_⟩
  cases h : f.eval v <;> rw [h] at p
  · exact mt g.eventual.mp (Control.skip p.value)
  exact g.completes (n:=1) (Control.take p.value)

theorem reaches (f : Formula α) (v : α → Bool) :
    alarm.eventually (row f v) ↔ f.eval v=true := by
  have t := (normal f v).2
  cases h : f.eval v <;> rw [h] at t
  · exact iff_of_false t (by decide)
  exact iff_of_true ⟨_,t.1⟩ rfl

theorem bound (f : Formula α) :
    count f+3≤12*4^f.depth ∧ report f≤1028160*4^f.depth := by
  have s : count f+3≤12*4^f.depth := Formula.size f false
  exact ⟨s,by unfold report;omega⟩

def code (f : Formula α) (bindings : Code (α → Bool)) : Encoding :=
  let m := fun b => machine f (bindings b)
  FeedRail.encoding (fun b => origin (m b)) (fun b => extent (m b) [])
    (fun b => driver (m b) []) (fun _ => symbol 0)

theorem installed (f : Formula α) (bindings : Code (α → Bool)) (b : List Bool) :
    (code f bindings).row b=row f (bindings b) := by
  have even : time (machine f (bindings b))%2=0 := by rw [(geometry _ _).2];omega
  exact programmed (fun w => machine f (bindings w)) (fun _ => symbol 0) (fun _ => []) b even

def valuation (b : List Bool) (j : Nat) := b[j]?.getD false

theorem alarm_iff (f : Formula Nat) (b : List Bool) :
    alarm.eventually ((code f valuation).row b) ↔ f.eval (valuation b)=true := by
  rw [installed,reaches]

def margin (n : Nat) := 155*(6*(408*n)+3*countFor (4080*n)+9)

theorem aligned (f : Formula α) (v : α → Bool) (j : Nat) (hj : margin (count f)≤j) :
    row f v (-↑j)=Control.ground 0 j := by
  let m := machine f v
  have d : time m=4080*count f := (geometry f v).2
  have p := Motion.fixed (final_ground (time m) []) m (by omega)
  have b : width m+186*(time m/2)+(distance (time m)+spanFor (time m) [])=
      width m+distance (time m)+margin (count f) := by
    unfold spanFor margin
    rw [d,List.length_nil]
    omega
  rw [b] at p
  rw [row,full,load,start,←FeedRail.shifts]
  exact FeedRail.aligned p hj

end Rule30.Watched.Control.Motion.Quint
