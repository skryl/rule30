import Rule30.TwoSixAlertLoad

/-!
The prefix through the alarm and the entire register stream are
from the same trajectory. This is a guarantee through tick 13 for
the stationary detector. Subsequent reports on the moving output
are separate from stationary-alarm qualification.
-/
namespace Rule30.Two.Six.Chain.Alert
open Cell (Job)
open Ray (Label Table)
variable {m : Nat}

def pair (z : Job m) := (z.alarm true,z.alarm false)
def input (z : Job m) :=
  row (pair z) (bus z) (size z) (Cell.sense z.mode z.low).1 (Cell.sense z.mode z.low).2

def stream (x : Row) := read (run x 13) (-6)

theorem stream_time (x : Row) (i : Nat) :
    stream x i=run x (13+8*(i+1)) (-2-8*(i+1:Int)) := by
  rw [stream,read,stage,Ruler.frame,← run_add]
  congr 1
  unfold addr;omega

theorem finite (z : Job m) (i : Int) (h : i< -19-16*size z ∨ 8<i) :
    input z i=false := support _ _ _ _ h

theorem actual (z : Job m) : Set (input z) (run (input z) 1) z.answer :=
  (head _ _ _ _ _).plain

theorem answer (z : Job m) : run (input z) 1 6=z.answer := (actual z).1

theorem output (z : Job m) {y : Row} {b : Bool} (u : Set (input z) y b) :
    Shows z (read (run y 12) (-6)) b := by
  obtain ⟨a,t⟩ := ready (valid z) u
  intro i l
  rw [a.selected l,t]

theorem observed (z : Job m) : Shows z (stream (input z)) z.answer := by
  rw [stream,show 13=1+12 by decide,run_add]
  exact output z (actual z)

theorem report (z : Job m) {y : Row} {b : Bool} (u : Set (input z) y b)
    (t : Nat) (l : t≤12) :
    detector.fires (run y t) ↔ t=12 ∧ z.alarm b=true := by
  have h := (head (pair z) (bus z) (size z) _ _).report (valid z) u t l
  cases b <;> exact h

theorem deadline (z : Job m) (t : Nat) (l : t≤13) :
    detector.fires (run (input z) t) ↔ t=13 ∧ z.alarm z.answer=true := by
  cases t with
  | zero =>
    have h : ¬detector.fires (input z) := (head _ _ _ _ _).dark
    exact iff_of_false h (fun v => by have := v.1;omega)
  | succ t =>
    rw [show t+1=1+t by omega,run_add,report z (actual z) t (by omega)]
    simp only [show 1+t=13 ↔ t=12 by omega]

theorem instruction (z : Job m) (v : Allowed z.xs) :
    decode (stream (input z)) m z.xs.length=Finite.step z.p (z.q,z.xs) ∧
    ∀ t≤13, detector.fires (run (input z) t) ↔
      t=13 ∧ Finite.stopped z.p (Finite.step z.p (z.q,z.xs)) := by
  constructor
  · rw [(observed z).result v,← z.selected_record v,z.physical.record v z.ordinary]
  intro t l
  rw [deadline z t l,← z.physical.halt,z.stop v]

def edit (z : Job m) (b : Bool) := replace (run (input z) 1) 6 b

theorem change (z : Job m) (v : Allowed z.xs) (b : Bool) :
    (∀ i, i≠6 → edit z b i=run (input z) 1 i) ∧
    (∀ t≤12, detector.fires (run (edit z b) t) ↔ t=12 ∧ z.alarm b=true) ∧
    decode (read (run (edit z b) 12) (-6)) m z.xs.length=
      (z.label b,sweep (Cell.active z.mode b) 0 z.xs) := by
  have u : Set (input z) (edit z b) b := override _ _
  exact ⟨u.2,report z u,(output z u).result v⟩

end Rule30.Two.Six.Chain.Alert
