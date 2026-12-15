import Rule30.TwoReachFirstGlobalSize

/-!
A common autonomous pin schedule for every table dimension, entry and
pair of inputs. The dense row supplies one bit at the same coordinates
for all instances. Only its values are instance-dependent. The observer
still samples a moving packet, and the input ray is infinite. A finite
cut at any stage gives the alternative stationary detector theorem.
-/
namespace Rule30.Two.Reach.First.Global
open Ray (Label State Table)
open Barrington (runPins Cycle)
open Barrington.Uniform (Atom values)
open Feedback.Five (detector)
variable {m : Nat}

private theorem chronological (v : Atom → Bool) (t : Nat) (s : Feedback.Five.State) :
    runPins v (Flow.series stages t) s=
      runPins v (Unique.choose (List.range (t+1)) stage .a) s := by
  induction t with
  | zero =>
    rw [Flow.series,Barrington.join,Flow.identity]
    simp [Unique.choose,List.range_succ,stages]
  | succ t ih =>
    have e : Unique.choose (List.range (t+1+1)) stage .a=
        Unique.choose (List.range (t+1)) stage .a++stages (t+1) := by
      rw [List.range_succ]
      simp [Unique.choose,stages]
    rw [Flow.series,Barrington.join,Flow.identity,Barrington.join,ih,e,Barrington.join]

theorem answers (p : Table m) (s : State m) :
    Flow.answers stages (values p s) (accepted (values p s)) := by
  intro t z
  rw [chronological]
  exact Unique.choose_ok List.nodup_range (stage_ok p s) (exclusive p s) _ _

def row (p : Table m) (s : State m) := Flow.row stages (values p s)
def tick := Flow.tick stages
def site := Flow.site stages
def epoch (m h : Nat) := release m h-1

theorem sample (p : Table m) (s : State m) (t : Nat) :
    run (row p s) (tick t) (site t)=false ↔
      ∃ i, release m i≤t+1 ∧ stopped p (iterateSource (step p) s i) := by
  rw [row,tick,site,Flow.sample (answers p s),Bool.not_eq_false',accepted_iff]

theorem epoch_succ (m h : Nat) : epoch m h+1=release m h := by
  have l : 0<release m h := Nat.mul_pos (Nat.succ_pos _) (positive m)
  unfold epoch
  omega

theorem bounded (p : Table m) (s : State m) (h : Nat) :
    run (row p s) (tick (epoch m h)) (site (epoch m h))=false ↔
      ∃ i, i≤h ∧ stopped p (iterateSource (step p) s i) := by
  rw [sample,epoch_succ]
  have e (i : Nat) : release m i≤release m h ↔ i≤h := by
    constructor
    · intro l
      exact Nat.le_of_succ_le_succ (Nat.le_of_mul_le_mul_right l (positive m))
    exact fun l => Nat.mul_le_mul_right _ (Nat.succ_le_succ l)
  simp only [e]

theorem resources (m h : Nat) :
    tick (epoch m h)≤39*(release m h*release m h+2*release m h) := by
  have v := time (epoch m h)
  rw [epoch_succ] at v
  exact v

theorem stable (p : Table m) (s : State m) :
    Halts (step p) (stopped p) s ↔
      ∃ k, ∀ t, k≤t → run (row p s) (tick t) (site t)=false := by
  constructor
  · rintro ⟨i,g⟩
    exact ⟨epoch m i,fun t l => (sample p s t).mpr
      ⟨i,by have := epoch_succ m i;omega,g⟩⟩
  rintro ⟨k,e⟩
  obtain ⟨i,_,g⟩ := (sample p s k).mp (e k (by omega))
  exact ⟨i,g⟩

theorem halts (p : Table m) (s : State m) :
    Halts (step p) (stopped p) s ↔ ∃ t, run (row p s) (tick t) (site t)=false := by
  constructor
  · intro b
    obtain ⟨k,e⟩ := (stable p s).mp b
    exact ⟨k,e k (by omega)⟩
  rintro ⟨t,e⟩
  obtain ⟨i,_,g⟩ := (sample p s t).mp e
  exact ⟨i,g⟩

theorem raw (p : Table m) (s : State m) (k : Nat) :
    run (row p s) (39*k) (Dense.wire k)=Barrington.read (values p s) (Flow.pin stages k) :=
  Flow.launch _ _ _

theorem intervened (p : Table m) (s : State m) {k t : Nat} (e : k≤t) :
    let z := Recurrent.toggle (run (row p s) (Flow.onset stages k)) (Flow.contact stages k)
    run z (tick t-Flow.onset stages k) (site t)=true ↔
      ∃ i, release m i≤t+1 ∧ stopped p (iterateSource (step p) s i) := by
  change run (Flow.invert stages (values p s) k) (Flow.tick stages t-_) (Flow.site stages t)=true ↔ _
  rw [Flow.switched (answers p s) e,accepted_iff]

theorem separated (p : Table m) (s : State m) (t : Nat) :
    run (Flow.sparse stages (values p s)) (Flow.time stages t) (Flow.place stages t)=false ↔
      ∃ i, release m i≤t+1 ∧ stopped p (iterateSource (step p) s i) := by
  rw [Flow.sparse_sample (answers p s),Bool.not_eq_false',accepted_iff]

def finite (p : Table m) (s : State m) (t : Nat) :=
  Unique.Board.install (Flow.series stages t) (values p s) true

theorem pulse (p : Table m) (s : State m) (t j : Nat) :
    detector.fires (run (finite p s t) j) ↔
      j=Unique.Board.deadline (Flow.series stages t) ∧
        ∃ i, release m i≤t+1 ∧ stopped p (iterateSource (step p) s i) := by
  rw [finite,Unique.Board.pulse,← accepted_iff]
  apply and_congr Iff.rfl
  change runPins (values p s) (Flow.series stages t) 4=0 ↔ _
  rw [answers p s t]
  cases accepted (values p s) t <;> decide

theorem finite_time (t : Nat) :
    Unique.Board.deadline (Flow.series stages t)≤
      13*(2049*(3*((t+1)*(t+1)+2*(t+1))+109))+4 := by
  have e := size t
  unfold Flow.count at e
  unfold Unique.Board.deadline Unique.Board.count Feedback.Five.date Feedback.Five.delay
    Feedback.Five.turns
  omega

end Rule30.Two.Reach.First.Global
