import Rule30.DoubleTapePentParcelRun
import Rule30.DoubleTapePentUniversal

/-!
Every two-counter instance uses the same schedule and the same
stationary detector. Cycle b matches the existing one-cell request,
so there are no initial literals or delimiter literals. The infinite
western stream still depends on the input arbitrarily far away.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Parcel
open Rule30.Two
open Barrington.Uniform (Atom values)
open Reach.First
open Ray (Table)
open Circuit (request)
open Flash (alarm)
set_option Elab.async false

def source (v : Atom → Bool) : Words := fun t =>
  (Global.stage t .b).map (Barrington.read v)

def time (n : Nat) := duration (source (fun _ => false)) n
def moment (t : Nat) := date (source (fun _ => false)) t

variable {m : Nat}

theorem sequence (v : Atom → Bool) (n : Nat) :
    letters (source v) n=
      (Reach.Unique.choose (List.range n) Global.stage .b).map (Barrington.read v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [letters_next,ih,List.range_succ]
    simp only [Reach.Unique.choose,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.map_append,source]

theorem spent (v : Atom → Bool) (n : Nat) :
    (letters (source v) n).length≤Global.total n n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have g := Global.step_total .b n (n+1)
    rw [Global.total] at g
    rw [letters_next,List.length_append,source,List.length_map,Global.stage]
    omega

theorem budget (n : Nat) : time n≤8610*((n*n)/12)+8391*n := by
  let v : Atom → Bool := fun _ => false
  have a := Nat.le_trans (spent v n) (Global.total_bound n n)
  have b := bound (source v) n
  change duration (source v) n≤_
  omega

theorem independent (v w : Atom → Bool) (n : Nat) :
    duration (source v) n=duration (source w) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [duration,duration,ih];simp only [source,List.length_map]

theorem fixed (v : Atom → Bool) (t : Nat) : date (source v) t=moment t := by
  rw [moment,date,date,independent v (fun _ => false)]
  simp only [source,List.length_map]

theorem verdict (p : Table m) (s : Ray.State m) (b : Bool) (t : Nat) :
    result (source (values p s)) (request b) t=0 ↔ (Universal.ready p s t ↔ b=true) := by
  have u := Reach.Unique.choose_ok (List.nodup_range (n:=t+1)) (Global.stage_ok p s)
    (Global.exclusive p s) .b (label (request b))
  rw [result,sequence]
  change label (Barrington.runPins (values p s)
    (Reach.Unique.choose (List.range (t+1)) Global.stage .b) _)=0 ↔ _
  rw [u]
  change label (Barrington.Cycle.b.effect (Global.accepted (values p s) t) (label (request b)))=0 ↔ _
  rw [←show Global.accepted (values p s) t=true ↔ Universal.ready p s t
    from Global.accepted_iff _ _ _]
  cases b <;> cases Global.accepted (values p s) t <;> decide

def machine (p : Table m) (s : Ray.State m) (b : Bool) :=
  input (source (values p s)) (request b)
def bounded (p : Table m) (s : Ray.State m) (h : Nat) :=
  finite (source (values p s)) (Global.epoch m h+1) (request true)

theorem query (p : Table m) (s : Ray.State m) (j : Int) :
    machine p s false j≠machine p s true j ↔ j= -2 := Stream.single _ _

theorem exact_time (p : Table m) (s : Ray.State m) (b : Bool) (t : Nat) :
    (alarm 35 0).fires (run (machine p s b) t) ↔
      ∃ d,t=moment d ∧ (Universal.ready p s d ↔ b=true) := by
  rw [machine,events]
  simp only [fixed,verdict]

theorem eventually (p : Table m) (s : Ray.State m) :
    Halts (Two.step p) (stopped p) s ↔ (alarm 35 0).eventually (machine p s true) := by
  rw [Universal.halts,Detector.eventually]
  simp only [Universal.sample,exact_time]
  exact ⟨fun ⟨d,h⟩ => ⟨_,d,rfl,h⟩,fun ⟨_,d,_,h⟩ => ⟨d,h⟩⟩

theorem finite_exact (p : Table m) (s : Ray.State m) (h t : Nat) :
    (alarm 35 0).fires (run (bounded p s h) t) ↔
      ∃ d,d≤Global.epoch m h ∧ t=moment d ∧ Universal.ready p s d := by
  rw [bounded,finite_events]
  simp only [fixed,verdict,iff_true,Nat.lt_succ_iff]

theorem finite_halts (p : Table m) (s : Ray.State m) (h : Nat) :
    (alarm 35 0).eventually (bounded p s h) ↔ Barrington.Machine.accepts p s h := by
  rw [←Universal.threshold,Detector.eventually]
  constructor
  · rintro ⟨t,e⟩
    obtain ⟨d,l,_,i,k,g⟩ := (finite_exact _ _ _ _).mp e
    exact ⟨i,by omega,g⟩
  intro e
  exact ⟨_,(finite_exact _ _ _ _).mpr ⟨_,Nat.le_refl _,rfl,e⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Parcel
