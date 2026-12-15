import Rule30.DoubleTapePentTempoFlow

/-!
Finite inputs have a common periodic exterior, an instance-independent
clock, and the same fixed literal pin irrespective of the mark.
A single detector handles every bounded two-counter query.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Tempo
open Rule30.Two
open Reach.First.Flow (Stages answers)
open Circuit (request)
open Flash (alarm)
set_option Elab.async false
variable {α : Type}

def duration (f : Stages α) (h : Nat) := 6201*Flow.count f h+365*(h+1)
def encoder (f : Stages α) (v : List Bool → α → Bool) (b : Bool) (h : Nat) :=
  Flash.encoder (fun w => plan f (v w)) (fun _ => Flow.count f h) (fun _ => request b)

theorem physical (f : Stages α) (v : List Bool → α → Bool) (b : Bool) (h : Nat)
    (w : List Bool) : (encoder f v b h).row w=finite f (v w) b h :=
  Flash.physical _ _ _ _

theorem geometry (f : Stages α) (v : List Bool → α → Bool) (b : Bool) (h : Nat)
    (w : List Bool) :
    (encoder f v b h).start w=Flash.cut (duration f h) ∧
    ((encoder f v b h).data w).length=Flash.size (duration f h) := by
  simp only [encoder,Flash.encoder,List.length_ofFn,total,duration,and_self]

theorem finite_query (f : Stages α) (v : α → Bool) (h : Nat) (j : Int) :
    finite f v false h j≠finite f v true h j ↔ j= -2 := Flash.single _ _ _

theorem fixed (f : Stages α) (v w : α → Bool) (i : Nat) :
    Stream.clock (plan f v) i=Stream.clock (plan f w) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Stream.clock,Stream.clock,ih,Loop.period,Loop.period,cost,cost]

theorem pin (f : Stages α) (v : α → Bool) (i : Nat) {x y : Row} {s : State}
    (d : Down x ((plan f v i).make y)) (a : Mode x s) :
    run x 533 (-249)=Barrington.read v (Flow.pin f i) := by
  have l := Loop.released (p:=plan f v i) d a
  simp only [plan,Flow.stream] at l
  split at l
  · have e := l.split.1.front.1
    rw [atPort,exposed] at e
    exact e
  have e := l.front.1
  rw [atPort,exposed] at e
  exact e

theorem command (f : Stages α) (v : α → Bool) (b : Bool) (i : Nat) :
    run (test f v b) (Stream.clock (plan f v) i+533) (-249)=
      Barrington.read v (Flow.pin f i) := by
  have a := (Stream.execute (plan f v) (request b) i).1
  rw [test,run_add]
  exact pin f v i a.prepared a.2

theorem finite_command (f : Stages α) (v : α → Bool) (b : Bool) (h i : Nat)
    (l : i<Flow.count f h) :
    run (finite f v b h) (Stream.clock (plan f v) i+533) (-249)=
      Barrington.read v (Flow.pin f i) := by
  have a := Flash.prepared (plan f v) (Flow.count f h) (request b) (Nat.le_of_lt l)
  rw [finite,run_add]
  exact pin f v i (a.current l) a.2

open Barrington.Uniform (values)
open Reach.First.Global (stages accepted_iff epoch)
open Ray (Table)
variable {m : Nat}

def bounded (p : Table m) (s : Ray.State m) (h : Nat) :=
  finite stages (values p s) true (epoch m h)

theorem finite_exact (p : Table m) (s : Ray.State m) (h t : Nat) :
    (alarm 10 0).fires (run (bounded p s h) t) ↔
      ∃ d,d≤epoch m h ∧ t=date stages d ∧ Universal.ready p s d := by
  rw [bounded,finite_events (Reach.First.Global.answers p s)]
  simp only [accepted_iff,Universal.ready]

theorem finite_halts (p : Table m) (s : Ray.State m) (h : Nat) :
    (alarm 10 0).eventually (bounded p s h) ↔ Barrington.Machine.accepts p s h := by
  rw [←Universal.threshold,Detector.eventually]
  constructor
  · rintro ⟨t,e⟩
    obtain ⟨d,l,_,i,k,g⟩ := (finite_exact _ _ _ _).mp e
    exact ⟨i,by omega,g⟩
  intro e
  exact ⟨_,(finite_exact _ _ _ _).mpr ⟨_,Nat.le_refl _,rfl,e⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Tempo
