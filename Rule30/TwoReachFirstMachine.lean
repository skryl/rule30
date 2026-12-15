import Rule30.TwoReachFirstScript
import Rule30.TwoReachFirstPolarity
import Rule30.TwoReachUniqueBoard

/-!
One dense infinite Rule 30 row for all horizons at a fixed label count
and entry. The first-HALT schedule depends on neither input nor table
contents. At the designated boundaries the five-state packet is 4 until
the single turn to 0. Both a separated literal row and finite stationary
detector versions execute the same pin sequence.
-/
namespace Rule30.Two.Reach.First.Machine
open Ray (Label State Table)
open Paths (Atom)
open Feedback.Five (detector)
open Barrington (runPins Cycle)
variable {m : Nat}

def stages (q : Label m) : Flow.Stages (Atom m) := fun h => script q (batch q h) .a
def values (p : Table m) (s : State m) := Paths.read p s.x s.y
def accepted (p : Table m) (s : State m) (h : Nat) := (through s.pc h).any (verdict p s)
def row (p : Table m) (s : State m) := Flow.row (stages s.pc) (values p s)
def tick (q : Label m) := Flow.tick (stages q)
def site (q : Label m) := Flow.site (stages q)
def budget (m h : Nat) := Pool.cap m h*unit m+2*(h+1)

theorem acts (q : Label m) (v : Atom m → Bool) (h : Nat) (z : Feedback.Five.State) :
    runPins v (Flow.series (stages q) h) z=runPins v (pins q h) z := by
  induction h with
  | zero => rw [Flow.series,Barrington.join,Flow.identity];rfl
  | succ h ih =>
    rw [Flow.series,Barrington.join,Flow.identity,Barrington.join,ih,
      pins,pins,through,script_append,Barrington.join]
    rfl

theorem answers (p : Table m) (s : State m) :
    Flow.answers (stages s.pc) (values p s) (accepted p s) := by
  intro h z
  rw [acts]
  exact script_ok p s (through_distinct _ _) _ _

theorem total (q : Label m) (h : Nat) :
    Flow.count (stages q) h=(pins q h).length+2*(h+1) := by
  unfold Flow.count
  induction h with
  | zero => simp [Flow.series,Flow.mark,pins,through,stages]
  | succ h ih =>
    rw [Flow.series,List.length_append,List.length_append,ih,pins,pins,through,
      script_append,List.length_append,show (Flow.mark (α:=Atom m)).length=2 by rfl]
    unfold stages
    omega

theorem resources (q : Label m) (h : Nat) : tick q h≤39*budget m h := by
  unfold tick Flow.tick budget
  rw [total]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (size _ _) _)

theorem sample (p : Table m) (s : State m) (h : Nat) :
    run (row p s) (tick s.pc h) (site s.pc h)=false ↔
      ∃ t, t≤h ∧ stopped p (iterateSource (step p) s t) := by
  rw [row,tick,site,Flow.sample (answers p s),Bool.not_eq_false',accepted,through_eval]

theorem halts (p : Table m) (s : State m) :
    Halts (step p) (stopped p) s ↔ ∃ h, run (row p s) (tick s.pc h) (site s.pc h)=false := by
  constructor
  · rintro ⟨t,v⟩
    exact ⟨t,(sample p s t).mpr ⟨t,by omega,v⟩⟩
  rintro ⟨h,g⟩
  obtain ⟨t,_,v⟩ := (sample p s h).mp g
  exact ⟨t,v⟩

theorem permanent (p : Table m) (s : State m) :
    Halts (step p) (stopped p) s ↔
      ∃ k, ∀ h, k≤h → run (row p s) (tick s.pc h) (site s.pc h)=false := by
  constructor
  · rintro ⟨t,v⟩
    exact ⟨t,fun h e => (sample p s h).mpr ⟨t,e,v⟩⟩
  rintro ⟨k,g⟩
  exact (halts p s).mpr ⟨k,g k (by omega)⟩

theorem intervened (p : Table m) (s : State m) {k h : Nat} (e : k≤h) :
    let f := stages s.pc
    let z := Recurrent.toggle (run (row p s) (Flow.onset f k)) (Flow.contact f k)
    run z (tick s.pc h-Flow.onset f k) (site s.pc h)=true ↔
      ∃ t, t≤h ∧ stopped p (iterateSource (step p) s t) := by
  dsimp only
  change run (Flow.invert (stages s.pc) (values p s) k) _ _=true ↔ _
  rw [tick,site,Flow.switched (answers p s) e,accepted,through_eval]

theorem separated (p : Table m) (s : State m) (h : Nat) :
    let f := stages s.pc
    run (Flow.sparse f (values p s)) (Flow.time f h) (Flow.place f h)=false ↔
      ∃ t, t≤h ∧ stopped p (iterateSource (step p) s t) := by
  dsimp only
  rw [Flow.sparse_sample (answers p s),Bool.not_eq_false',accepted,through_eval]

def finite (p : Table m) (s : State m) (h : Nat) (b : Bool) :=
  Unique.Board.install (Flow.series (stages s.pc) h) (values p s) b

theorem pulse (p : Table m) (s : State m) (h t : Nat) (b : Bool) :
    detector.fires (run (finite p s h b) t) ↔
      t=Unique.Board.deadline (Flow.series (stages s.pc) h) ∧
        ((∃ i, i≤h ∧ stopped p (iterateSource (step p) s i)) ↔ b=true) := by
  rw [finite,Unique.Board.pulse,← through_eval]
  apply and_congr Iff.rfl
  change runPins (values p s) (Flow.series (stages s.pc) h) (Feedback.Five.act b 2)=0 ↔
    (accepted p s h=true ↔ b=true)
  rw [answers p s h]
  cases accepted p s h <;> cases b <;> decide

end Rule30.Two.Reach.First.Machine
