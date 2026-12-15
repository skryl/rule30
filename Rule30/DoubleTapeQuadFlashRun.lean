import Rule30.DoubleTapeQuadFlashLoop

/-!
Both unlimited streams and finite words support the same detector.
No test packets or reporting waits enter the stream.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Flash
open Arithmetic Two.Feedback
set_option Elab.async false

def date (i : Nat) := 9170*i+1612
def Regular (p : Stream) := ∀ i,(p i).device.cost=80

variable {x : Row} {s q r : State} {p : Stream} {n i k t : Nat}

theorem Regular.period (h : Regular p) (i : Nat) : (p i).period=9170 := by
  rw [Loop.period,h i]

theorem Regular.clock (h : Regular p) (i : Nat) : Stream.clock p i=9170*i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Stream.clock,ih,h.period,Nat.mul_succ]

theorem Regular.seen (h : Regular p) (s : State) (i : Nat) :
    Seen (run (Stream.input p s) (date i)) (Stream.state p s (i+1)) := by
  have a := (Stream.execute p s i).1
  rw [h.clock] at a
  rw [date,run_add,Stream.state]
  exact emitted a.prepared a.2 (h i)

theorem live (h : Regular p) (s q : State) (t : Nat) :
    (alarm q).fires (run (Stream.input p s) t) ↔
      ∃ i, t=date i ∧ Stream.state p s (i+1)=q := by
  constructor
  · intro a
    let i := (t+2972)/9170
    exact ⟨i,((h.seen s i).window (by unfold i date;omega) (by unfold i date;omega)).mp a⟩
  rintro ⟨i,rfl,e⟩
  exact (h.seen s i).read.mpr e

def load (p : Stream) (i : Nat) : Nat → Row
  | 0 => cap
  | n+1 => (p i).make (load p (i+1) n)

def floor (p : Stream) (n i : Nat) := load p i (n-i)
def input (p : Stream) (n : Nat) (s : State) : Row := fun j =>
  if j< -2 then floor p n 0 (j+2) else Quad.select (seed 3) s j

def channel (p : Stream) (n : Nat) : Channel p n where
  delay := 0
  floor := floor p n
  issue := by
    intro i x q l d m
    rw [floor,show n-i=n-(i+1)+1 by omega,load] at d
    exact ⟨d,m⟩

abbrev Ready (p : Stream) (n i : Nat) (x : Row) (q : State) :=
  (channel p n).Ready i x q

theorem ready (p : Stream) (n : Nat) (s : State) :
    Ready p n 0 (input p n s) s := by
  refine ⟨?_,((seed_ready 3).select s).copy (fun _ _ => if_neg (by omega))⟩
  intro j hi
  rw [shift,input,if_pos (by omega),show j+ -2+2=j by omega]
  rfl

theorem done (h : Ready p n n x q) : End x q := by
  have d : Down x (floor p n n) := h.1
  rw [floor,Nat.sub_self,load] at d
  exact ⟨d,h.2⟩

theorem launch (a : Ready p n i x q) (lt : i<n) (h : Regular p) :
    Seen (run x 1612) ((p i).next q) ∧
      Ready p n (i+1) (run x 9170) ((p i).next q) := by
  obtain ⟨d,m⟩ := (channel p n).issue lt a.1 a.2
  have k := (Loop.send (p:=p i) d m).2
  rw [h.period] at k
  exact ⟨emitted d m (h i),k⟩

theorem execute (h : Regular p) (s : State) (l : i≤n) :
    Ready p n i (run (input p n s) (9170*i)) (Stream.state p s i) := by
  induction i with
  | zero => exact ready _ _ _
  | succ i ih =>
    rw [Nat.mul_succ,run_add,Stream.state]
    exact (launch (ih (by omega)) l h).2

theorem display (h : Regular p) (s : State) (l : i<n) :
    Seen (run (input p n s) (date i)) (Stream.state p s (i+1)) := by
  rw [date,run_add,Stream.state]
  exact (launch (execute h s (Nat.le_of_lt l)) l h).1

theorem report (h : Regular p) (n : Nat) (s q : State) (t : Nat) :
    (alarm q).fires (run (input p n s) t) ↔
      ∃ i, i<n ∧ t=date i ∧ Stream.state p s (i+1)=q := by
  constructor
  · intro a
    let i := (t+2972)/9170
    by_cases l : i<n
    · exact ⟨i,l,((display h s l).window (by unfold date i;omega) (by unfold date i;omega)).mp a⟩
    exact False.elim (exclude (done (execute h s (Nat.le_refl n))) (by unfold i at l;omega) a)
  rintro ⟨i,l,rfl,e⟩
  exact (display h s l).read.mpr e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Flash
