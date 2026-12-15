import Rule30.DoubleTapePentFinite
import Rule30.TwoReachFirstMachine
import Rule30.TwoBarringtonMachine

/-!
Specialize the stationary schedule to a fixed label count and entry.
Every table and both operands share the same query locations. For
each horizon the autonomous version has fixed periodic exteriors,
and a second version accepts the pin values on a common blank program.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Machine
open Rule30.Two
open Rule30.Two.Reach.First.Machine (stages values answers accepted budget)
open Rule30.Two.Ray (Label Table)
open Rule30.Two.Barrington.Machine (accepts)
set_option Elab.async false
variable {m : Nat}

def row (p : Table m) (s : Ray.State m) (b : Bool) := Flow.row (stages s.pc) (values p s) b
def tick (q : Label m) := Flow.tick (stages q)
def date (q : Label m) := Flow.date (stages q)
def encoder (p : Table m) (q : Label m) (b : Bool) (h : Nat) :=
  Flow.encoder (stages q) (Barrington.Machine.values p) b h
def finite (p : Table m) (s : Ray.State m) (b : Bool) (h : Nat) :=
  (encoder p s.pc b h).row (Paths.input s.x s.y)
def blank (q : Label m) (b : Bool) (h : Nat) :=
  Flow.finite (stages q) (fun _ => false) b h
def pins (p : Table m) (s : Ray.State m) (h : Nat) :=
  Flow.bits (stages s.pc) (values p s) h

theorem counted (q : Label m) (h : Nat) :
    Flow.count (stages q) h≤6+budget m h := by
  rw [Flow.counted,Reach.First.Machine.total]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Reach.First.size q h) _) _

theorem resources (q : Label m) (h : Nat) : tick q h≤6201*(6+budget m h) :=
  Nat.mul_le_mul_left _ (counted q h)

theorem geometry (p : Table m) (q : Label m) (b : Bool) (h : Nat) (w : List Bool) :
    let t := date q h+9696
    (encoder p q b h).start w=Three.Report.End.cut t ∧
    ((encoder p q b h).data w).length=Report.size t := Flow.geometry _ _ _ _ _

theorem query (p : Table m) (s : Ray.State m) (j : Int) :
    row p s false j≠row p s true j ↔ j= -2 := Flow.query _ _ _

theorem pin (p : Table m) (s : Ray.State m) (b : Bool) (i : Nat) :
    run (row p s b) (6201*i+533) (-249)=
      Barrington.read (values p s) (Flow.pin (stages s.pc) i) := Flow.command _ _ _ _

theorem sample (p : Table m) (s : Ray.State m) (b : Bool) (h : Nat) :
    run (row p s b) (tick s.pc h) (-2)=false ↔ (accepts p s h ↔ b=true) := by
  rw [row,tick,Flow.sample (answers p s),Bool.eq_iff_iff,accepted,Reach.First.through_eval];rfl

theorem encoded (p : Table m) (s : Ray.State m) (b : Bool) (h : Nat) :
    finite p s b h=Flow.finite (stages s.pc) (values p s) b h := by
  rw [finite,encoder,Flow.physical]
  simp [Barrington.Machine.values,values,Paths.input,List.count_replicate]

theorem pulse (p : Table m) (s : Ray.State m) (b : Bool) (h t : Nat) :
    Report.alarm.fires (run (finite p s b h) t) ↔
      t=date s.pc h ∧ (accepts p s h ↔ b=true) := by
  rw [encoded,Flow.pulse (answers p s),Bool.eq_iff_iff,accepted,Reach.First.through_eval];rfl

theorem finite_query (p : Table m) (s : Ray.State m) (h : Nat) (j : Int) :
    finite p s false h j≠finite p s true h j ↔ j= -2 := by
  rw [encoded,encoded,Flow.finite_query]

theorem finite_command (p : Table m) (s : Ray.State m) (b : Bool) (h i : Nat)
    (l : i<Flow.count (stages s.pc) h) :
    run (finite p s b h) (6201*i+533) (-249)=
      Barrington.read (values p s) (Flow.pin (stages s.pc) i) := by
  rw [encoded,Flow.finite_command _ _ _ _ _ l]

theorem on_pin (p : Table m) (s : Ray.State m) (b : Bool) (h t : Nat) :
    Report.alarm.fires (Word.drive (pins p s h) (blank s.pc b h) t) ↔
      t=date s.pc h ∧ (accepts p s h ↔ b=true) := by
  rw [pins,blank,Flow.substitute (answers p s),Bool.eq_iff_iff,accepted,Reach.First.through_eval]
  rfl

theorem family (p : Table m) (s : Ray.State m) :
    Halts (Two.step p) (stopped p) s ↔ ∃ h, Report.alarm.eventually (finite p s true h) := by
  simp only [Detector.eventually,pulse,iff_true,exists_eq_left]
  constructor
  · rintro ⟨n,a⟩
    exact ⟨n,n,by omega,a⟩
  rintro ⟨_,t,_,a⟩
  exact ⟨t,a⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Machine
