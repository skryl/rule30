import Rule30.DoubleTapePentFinite
import Rule30.TwoReachFirstGlobalMachine

/-!
A single sequence of literal positions for all finite two-counter
tables and both unbounded inputs. Only the answers on the pins vary.
The infinite row may depend on the instance arbitrarily far west.
All bounded versions have a common exterior.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Universal
open Rule30.Two
open Rule30.Two.Barrington.Uniform (values)
open Rule30.Two.Reach.First.Global (stages accepted accepted_iff release epoch epoch_succ answers)
open Rule30.Two.Ray (Table)
set_option Elab.async false
variable {m : Nat}

def program (p : Table m) (s : Ray.State m) := Flow.stream stages (values p s)
def row (p : Table m) (s : Ray.State m) (b : Bool) := Flow.row stages (values p s) b
def tick := Flow.tick stages
def date := Flow.date stages
def ready (p : Table m) (s : Ray.State m) (d : Nat) :=
  ∃ i, Reach.First.Global.release m i≤d+1 ∧ stopped p (iterateSource (Two.step p) s i)
def finite (p : Table m) (s : Ray.State m) (b : Bool) (d : Nat) :=
  Flow.finite stages (values p s) b d

theorem resources (d : Nat) : tick d≤6201*(6+(d+1)*(d+1)+2*(d+1)) := by
  have u := Reach.First.Global.size d
  rw [tick,Flow.tick,Flow.counted]
  omega

theorem query (p : Table m) (s : Ray.State m) (j : Int) :
    row p s false j≠row p s true j ↔ j= -2 := Flow.query _ _ _

theorem pin (p : Table m) (s : Ray.State m) (b : Bool) (i : Nat) :
    run (row p s b) (6201*i+533) (-249)=Barrington.read (values p s) (Flow.pin stages i) :=
  Flow.command _ _ _ _

theorem sample (p : Table m) (s : Ray.State m) (b : Bool) (d : Nat) :
    run (row p s b) (tick d) (-2)=false ↔ (ready p s d ↔ b=true) := by
  rw [row,tick,Flow.sample (answers p s),Bool.eq_iff_iff,accepted_iff];rfl

theorem threshold (p : Table m) (s : Ray.State m) (h : Nat) :
    ready p s (epoch m h) ↔ Barrington.Machine.accepts p s h := by
  rw [ready,epoch_succ]
  have e (i : Nat) : Reach.First.Global.release m i≤Reach.First.Global.release m h ↔ i≤h := by
    constructor
    · intro l
      exact Nat.le_of_succ_le_succ (Nat.le_of_mul_le_mul_right l (Reach.First.Global.positive m))
    exact fun l => Nat.mul_le_mul_right _ (Nat.succ_le_succ l)
  simp only [e,Barrington.Machine.accepts]

theorem bounded (p : Table m) (s : Ray.State m) (h : Nat) :
    run (row p s true) (tick (epoch m h)) (-2)=false ↔ Barrington.Machine.accepts p s h := by
  simp only [sample,threshold,iff_true]

theorem halts (p : Table m) (s : Ray.State m) :
    Halts (Two.step p) (stopped p) s ↔ ∃ d, run (row p s true) (tick d) (-2)=false := by
  constructor
  · rintro ⟨h,e⟩
    exact ⟨epoch m h,(bounded _ _ _).mpr ⟨h,by omega,e⟩⟩
  rintro ⟨d,a⟩
  obtain ⟨i,_,e⟩ := (sample _ _ _ _).mp a |>.mpr rfl
  exact ⟨i,e⟩

theorem stable (p : Table m) (s : Ray.State m) :
    Halts (Two.step p) (stopped p) s ↔
    ∃ k, ∀ d, k≤d → run (row p s true) (tick d) (-2)=false := by
  constructor
  · rintro ⟨i,e⟩
    exact ⟨epoch m i,fun d l => (sample _ _ _ _).mpr ⟨fun _ => rfl,fun _ =>
      ⟨i,by have := epoch_succ m i;omega,e⟩⟩⟩
  rintro ⟨k,a⟩
  exact (halts p s).mpr ⟨k,a k (by omega)⟩

theorem pulse (p : Table m) (s : Ray.State m) (b : Bool) (d t : Nat) :
    Report.alarm.fires (run (finite p s b d) t) ↔
      t=date d ∧ (ready p s d ↔ b=true) := by
  rw [finite,Flow.pulse (answers p s),Bool.eq_iff_iff,accepted_iff];rfl

theorem finite_query (p : Table m) (s : Ray.State m) (d : Nat) (j : Int) :
    finite p s false d j≠finite p s true d j ↔ j= -2 := Flow.finite_query _ _ _ _

def blank (b : Bool) (d : Nat) := Flow.finite stages (fun _ => false) b d
def pins (p : Table m) (s : Ray.State m) (d : Nat) := Flow.bits stages (values p s) d

theorem on_pin (p : Table m) (s : Ray.State m) (b : Bool) (d t : Nat) :
    Report.alarm.fires (Word.drive (pins p s d) (blank b d) t) ↔
      t=date d ∧ (ready p s d ↔ b=true) := by
  rw [pins,blank,Flow.substitute (answers p s),Bool.eq_iff_iff,accepted_iff];rfl

theorem family (p : Table m) (s : Ray.State m) :
    Halts (Two.step p) (stopped p) s ↔ ∃ d, Report.alarm.eventually (finite p s true d) := by
  rw [halts]
  simp only [Detector.eventually,pulse,sample,exists_eq_left]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Universal
