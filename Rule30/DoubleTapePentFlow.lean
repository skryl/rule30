import Rule30.DoubleTapePentCircuit
import Rule30.TwoReachFirstFlow

/-!
Place an unlimited sequence of tests on one stationary five-state
receiver. The request changes one cell of the initial row. Both
the command pin and the sampled answer stay at fixed coordinates.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flow
open Rule30.Two
open Rule30.Two.Reach.First.Flow (Stages series answers)
open Circuit (request)
set_option Elab.async false
variable {α : Type}

def start : Barrington.Script α := [.low,.low,.low,.high,.low,.high]

def script (f : Stages α) (h : Nat) := start ++ series f h
def count (f : Stages α) (h : Nat) := (script f h).length
def tick (f : Stages α) (h : Nat) := 6201*count f h
def marked (f : Stages α) (i : Nat) :=
  (List.range (i+1)).any fun h => decide (count f h=i)
def pin (f : Stages α) (i : Nat) := (script f i)[i]?.getD .low
def stream (f : Stages α) (v : α → Bool) : Stream := fun i =>
  literal (Barrington.read v (pin f i))

def row (f : Stages α) (v : α → Bool) (b : Bool) :=
  Stream.input (stream f v) (request b)

def bits (f : Stages α) (v : α → Bool) (h : Nat) :=
  (script f h).map (Barrington.read v)

theorem length (f : Stages α) (v : α → Bool) (h : Nat) :
    (bits f v h).length=count f h := List.length_map _

theorem counted (f : Stages α) (h : Nat) :
    count f h=6+Reach.First.Flow.count f h := List.length_append

theorem bound (f : Stages α) (h : Nat) : h<count f h := by
  rw [counted]
  have := Reach.First.Flow.bound f h
  omega

theorem grows (f : Stages α) (h : Nat) : count f h<count f (h+1) := by
  rw [counted,counted]
  exact Nat.add_lt_add_left (Reach.First.Flow.grows _ _) _

theorem mark (f : Stages α) (i : Nat) : marked f i=true ↔ ∃ h, i=count f h := by
  rw [marked,List.any_eq_true]
  constructor
  · rintro ⟨h,_,e⟩
    exact ⟨h,(of_decide_eq_true e).symm⟩
  rintro ⟨h,rfl⟩
  exact ⟨h,List.mem_range.mpr (by have := bound f h;omega),decide_eq_true rfl⟩

theorem same (f : Stages α) {i h : Nat} (l : i<count f h) :
    pin f i=(script f h)[i] := by
  have append {j k : Nat} (e : j≤k) : ∃ w, script f k=script f j++w := by
    obtain ⟨w,g⟩ := Reach.First.Flow.later f e
    exact ⟨w,by rw [script,script,g,List.append_assoc]⟩
  have a : (script f i)[i]?=(script f h)[i]? := by
    rcases Nat.le_total i h with e|e
    · obtain ⟨w,r⟩ := append e
      rw [r,List.getElem?_append_left (bound f i)]
    obtain ⟨w,r⟩ := append e
    rw [r,List.getElem?_append_left l]
  rw [pin,a,List.getElem?_eq_getElem l]
  rfl

theorem clock (f : Stages α) (v : α → Bool) (i : Nat) :
    Stream.clock (stream f v) i=6201*i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Stream.clock,ih,stream,literal_period,Nat.mul_succ]

theorem command (f : Stages α) (v : α → Bool) (b : Bool) (i : Nat) :
    run (row f v b) (6201*i+533) (-249)=Barrington.read v (pin f i) := by
  have a := (Stream.execute (stream f v) (request b) i).1
  rw [row,←clock f v,run_add]
  exact Pent.pin (b:=Barrington.read v (pin f i)) a.prepared a.2

theorem query (f : Stages α) (v : α → Bool) (j : Int) :
    row f v false j≠row f v true j ↔ j= -2 := Stream.single _ _

theorem before (f : Stages α) (v : α → Bool) (q : State) (h : Nat) {i : Nat}
    (l : i≤count f h) :
    Stream.state (stream f v) q i=label (Barrington.runPins v ((script f h).take i) (label q)) := by
  induction i with
  | zero => exact (unlabel q).symm
  | succ i ih =>
    rw [Stream.state,ih (by omega),stream,literal_next,unlabel,same f l,
      List.take_succ_eq_append_getElem l,Barrington.join]
    rfl

variable {f : Stages α} {v : α → Bool} {a : Nat → Bool}

theorem evaluated (u : answers f v a) (b : Bool) (h : Nat) :
    Feedback.Five.eval (bits f v h) (label (request b))=0 ↔ a h=b := by
  change Barrington.runPins v (script f h) _=0 ↔ _
  rw [script,Barrington.join,u h]
  have t : Barrington.runPins v start (label (request b))=(if b then 4 else 0) := by cases b <;> rfl
  rw [t]
  cases b <;> cases a h <;> decide

theorem state (u : answers f v a) (b : Bool) (h : Nat) :
    Stream.state (stream f v) (request b) (count f h)=0 ↔ a h=b := by
  rw [before f v _ h (Nat.le_refl _),count,List.take_length]
  exact (show ∀ s : State, label s=0 ↔ s=0 by decide) _ |>.trans (evaluated u b h)

theorem sample (u : answers f v a) (b : Bool) (h : Nat) :
    run (row f v b) (tick f h) (-2)=false ↔ a h=b := by
  have r := (Stream.execute (stream f v) (request b) (count f h)).1.2
  have now : ∀ (y : Row) (s : State), Mode y s → (y (-2)=false ↔ s=0) := by
    intro y s m
    have e : y (-2)=(raw s).testBit 0 :=
      m.now 0 ((show ∀ z : State, 0<width z by decide) s)
    rw [e]
    exact (show ∀ z : State, (raw z).testBit 0=false ↔ z=0 by decide) s
  rw [row,tick,←clock f v,now _ _ r,state u]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flow
