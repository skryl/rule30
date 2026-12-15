import Rule30.TwoReachFirstEdit
import Rule30.TwoBarringtonLiteral

/-!
Append-only scripts with a two-command identity marker at every stage.
Both the dense loader and the slower separated literal loader execute
the same command stream. A Boolean effect on a five-cycle is read as
one packet bit. The dense loader takes 39 ticks per pin.
-/
namespace Rule30.Two.Reach.First.Flow
open Barrington (Pin Script Cycle runPins)
open Feedback.Five
open Feedback.Five.Serial (Input words position)
variable {α : Type}

abbrev Stages (α : Type) := Nat → Script α
def mark : Script α := [.high,.high]
def series (f : Stages α) : Nat → Script α
  | 0 => f 0++mark
  | h+1 => series f h++f (h+1)++mark

def count (f : Stages α) (h : Nat) := (series f h).length

theorem identity (v : α → Bool) (s : State) : runPins v mark s=s := by
  change act true (act true s)=s
  decide +revert +kernel

theorem grows (f : Stages α) (h : Nat) : count f h<count f (h+1) := by
  simp [count,series,mark]

theorem bound (f : Stages α) (h : Nat) : h<count f h := by
  induction h with
  | zero => simp [count,series,mark]
  | succ h ih => exact Nat.lt_of_le_of_lt ih (grows f h)

theorem later (f : Stages α) {k h : Nat} (e : k≤h) :
    ∃ u, series f h=series f k++u := by
  induction h with
  | zero => rw [show k=0 by omega];exact ⟨[],by simp⟩
  | succ h ih =>
    by_cases v : k=h+1
    · rw [v];exact ⟨[],by simp⟩
    obtain ⟨u,g⟩ := ih (by omega)
    exact ⟨u++f (h+1)++mark,by rw [series,g];simp [List.append_assoc]⟩

def pin (f : Stages α) (k : Nat) := (series f k)[k]?.getD .low
def feed (f : Stages α) (v : α → Bool) : Input := fun k => Barrington.read v (pin f k)

theorem stable (f : Stages α) {k h : Nat} (e : k<count f h) :
    pin f k=(series f h)[k]?.getD .low := by
  unfold pin
  rcases Nat.le_total k h with u|u
  · obtain ⟨w,g⟩ := later f u
    rw [g,List.getElem?_append_left (bound f k)]
  obtain ⟨w,g⟩ := later f u
  rw [g,List.getElem?_append_left e]

theorem aligned (f : Stages α) (v : α → Bool) (h : Nat) :
    words (feed f v) (count f h)=(series f h).map (Barrington.read v) := by
  rw [← Barrington.Literal.prefix_eq]
  unfold words count
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [feed,stable f hi]
  rfl

def answers (f : Stages α) (v : α → Bool) (a : Nat → Bool) :=
  ∀ h s, runPins v (series f h) s=Cycle.a.effect (a h) s

def row (f : Stages α) (v : α → Bool) := Dense.row (feed f v) 4
def tick (f : Stages α) (h : Nat) := 39*count f h
def site (f : Stages α) (h : Nat) : Int := 5-18*↑(count f h)

theorem advancing (f : Stages α) (h : Nat) : tick f h<tick f (h+1) :=
  Nat.mul_lt_mul_of_pos_left (grows f h) (by decide)

theorem launch (f : Stages α) (v : α → Bool) (k : Nat) :
    run (row f v) (39*k) (Dense.wire k)=Barrington.read v (pin f k) :=
  Dense.launch _ _ _

variable {f : Stages α} {v : α → Bool} {a : Nat → Bool}

theorem sample (u : answers f v a) (h : Nat) :
    run (row f v) (tick f h) (site f h)=(!a h) := by
  have g := Dense.bit (feed f v) 4 (count f h) 5 (by decide)
  have r : eval ((series f h).map (Barrington.read v)) 4=Cycle.a.effect (a h) 4 := u h 4
  rw [aligned,r] at g
  have e (b : Bool) : (packet (Cycle.a.effect b 4)).testBit 5=(!b) := by cases b <;> rfl
  rw [e] at g
  exact g

def sparse (f : Stages α) (v : α → Bool) := Serial.start (feed f v) 4
def time (f : Stages α) (h : Nat) := 39*position (count f h)
def place (f : Stages α) (h : Nat) : Int := 5-18*↑(position (count f h))

theorem projected (f : Stages α) (v : α → Bool) (i : Int) (l : i<0) :
    sparse f v i=(Dwell.profile i ^^
      (Serial.mask i && Barrington.read v (pin f (Serial.index i)))) := by
  rw [sparse,Serial.start,if_pos l];rfl

theorem literal (f : Stages α) (v : α → Bool) (k : Nat) :
    sparse f v (Serial.site (position k))=Barrington.read v (pin f k) := by
  rw [sparse,Serial.start,if_pos (by unfold Serial.site;omega),Serial.positive];rfl

theorem sparse_sample (u : answers f v a) (h : Nat) :
    run (sparse f v) (time f h) (place f h)=(!a h) := by
  have g := (Serial.visit (feed f v) 4 (count f h)).2
  have r : eval ((series f h).map (Barrington.read v)) 4=Cycle.a.effect (a h) 4 := u h 4
  rw [aligned,r] at g
  have z := (g 5 (by decide)).symm
  have e (b : Bool) : (packet (Cycle.a.effect b 4)).testBit 5=(!b) := by cases b <;> rfl
  rw [e,Recurrent.frame,show 13*(3*position (count f h))=time f h by unfold time;omega,
    show 0+↑(5:Nat)-6*↑(3*position (count f h):Nat)=place f h by unfold place;omega] at z
  exact z

end Rule30.Two.Reach.First.Flow
