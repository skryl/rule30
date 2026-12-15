import Rule30.DoubleTapePentParcelCode

/-!
Fix the entry label and number of labels. The controller now answers
one source horizon per stage, without the delays for interleaving
other dimensions. Only raw atom values depend on the table and inputs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Parcel.Local
open Rule30.Two
open Reach.First
open Ray (Table Label)
open Circuit (request)
open Flash (alarm)
set_option Elab.async false
variable {m : Nat}

def pins (q : Label m) (t : Nat) := script q (batch q t) .b
def words (q : Label m) (v : Paths.Atom m → Bool) : Words :=
  fun t => (pins q t).map (Barrington.read v)
def supplied (p : Table m) (s : Ray.State m) := words s.pc (Machine.values p s)
def start (q : Label m) (h : Nat) := duration (words q (fun _ => false)) h
def report (q : Label m) (h : Nat) := date (words q (fun _ => false)) h
def machine (p : Table m) (s : Ray.State m) (b : Bool) := input (supplied p s) (request b)
def patch (p : Table m) (s : Ray.State m) (h : Nat) (b : Bool) :=
  finite (supplied p s) (h+1) (request b)

theorem sequence (q : Label m) (v : Paths.Atom m → Bool) (h : Nat) :
    letters (words q v) (h+1)=(script q (through q h) .b).map (Barrington.read v) := by
  induction h with
  | zero => rw [letters_next];rfl
  | succ h ih => rw [letters_next,ih,through.eq_2,script_append,List.map_append];rfl

theorem fixed (q : Label m) (v : Paths.Atom m → Bool) (n : Nat) :
    duration (words q v) n=start q n := by
  unfold start
  induction n with
  | zero => rfl
  | succ n ih => rw [duration,duration,ih];simp only [words,List.length_map]

theorem when_report (p : Table m) (s : Ray.State m) (h : Nat) :
    date (supplied p s) h=report s.pc h := by
  rw [supplied,report,date,date,fixed,start]
  simp only [words,List.length_map]

theorem budget (q : Label m) (h : Nat) :
    start q (h+1)≤8610*(Reach.Pool.cap m h*unit m/12)+8391*(h+1) := by
  apply Nat.le_trans (bound _ _)
  rw [sequence,List.length_map]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply (show ∀ a b : Nat,a≤b → a/12≤b/12 by intro a b e;omega)
  refine Nat.le_trans (script_size _ _ ?_ _) (Nat.mul_le_mul_right _ (quadratic _ _))
  intro a e
  obtain ⟨i,_,g⟩ := through_mem.mp e
  exact ⟨i,(member g).2.1⟩

theorem verdict (p : Table m) (s : Ray.State m) (b : Bool) (h : Nat) :
    result (supplied p s) (request b) h=0 ↔ (Barrington.Machine.accepts p s h ↔ b=true) := by
  rw [result,supplied,sequence]
  change label (Barrington.runPins (Paths.read p s.x s.y)
    (script s.pc (through s.pc h) .b) _)=0 ↔ _
  rw [script_ok p s (through_distinct _ _),Barrington.Machine.accepts,←through_eval]
  cases b <;> cases (through s.pc h).any (Reach.First.verdict p s) <;> decide

theorem exact_time (p : Table m) (s : Ray.State m) (b : Bool) (t : Nat) :
    (alarm 35 0).fires (run (machine p s b) t) ↔
      ∃ h,t=report s.pc h ∧ (Barrington.Machine.accepts p s h ↔ b=true) := by
  rw [machine,events]
  simp only [when_report,verdict]

theorem eventually (p : Table m) (s : Ray.State m) :
    Halts (Two.step p) (stopped p) s ↔ (alarm 35 0).eventually (machine p s true) := by
  rw [Detector.eventually]
  simp only [exact_time,iff_true,Barrington.Machine.accepts]
  exact ⟨fun ⟨i,h⟩ => ⟨_,i,rfl,i,Nat.le_refl _,h⟩,fun ⟨_,_,_,i,_,h⟩ => ⟨i,h⟩⟩

theorem finite_exact (p : Table m) (s : Ray.State m) (b : Bool) (n t : Nat) :
    (alarm 35 0).fires (run (patch p s n b) t) ↔
      ∃ h,h≤n ∧ t=report s.pc h ∧ (Barrington.Machine.accepts p s h ↔ b=true) := by
  rw [patch,finite_events]
  simp only [when_report,verdict,Nat.lt_succ_iff]

theorem finite_halts (p : Table m) (s : Ray.State m) (n : Nat) :
    (alarm 35 0).eventually (patch p s n true) ↔ Barrington.Machine.accepts p s n := by
  rw [Detector.eventually]
  simp only [finite_exact,iff_true,Barrington.Machine.accepts]
  constructor
  · rintro ⟨_,_,l,_,i,u,g⟩
    exact ⟨i,Nat.le_trans u l,g⟩
  exact fun ⟨i,u,g⟩ => ⟨_,n,Nat.le_refl _,rfl,i,u,g⟩

theorem command (p : Table m) (s : Ray.State m) (b : Bool) (h : Nat) {i : Nat}
    (l : i<(pins s.pc h).length) :
    run (machine p s b) (start s.pc h+8610*(i/12)+533+39*(i%12)) (site (i%12))=
      Barrington.read (Machine.values p s) (pins s.pc h)[i] := by
  have a := stage_pin (supplied p s) (request b) h (i:=i) (by rw [supplied,words,List.length_map];exact l)
  unfold supplied at a
  rw [launch,fixed,tick,←Nat.add_assoc] at a
  simpa only [machine,supplied,words,List.getElem_map] using a

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Parcel.Local
