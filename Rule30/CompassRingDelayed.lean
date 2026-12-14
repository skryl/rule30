import Rule30.CompassRingLeading

/-!
The delayed yes/no family used to obstruct moving observers has a
sharply timed fixed-site test. Its first match with the common
calibration is at different sampling indices on the two inputs.
A second comparison makes the test sound on arbitrary words.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Sensor
open Pulse (Word)
open Window (tape)
open CTS (next initial)

def index (b : Bool) (d : Nat) := 3*d+(if b then 1 else 2)

def alarm (z : Trace) (n : Nat) := stop z n && decide (n%3=1)

theorem split (b : Bool) (d : Nat) :
    tape b d=zeros (3*d+1)++false::[b] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [tape,show 3*(d+1)+1=3*d+1+1+1+1 by omega,zeros,
      List.replicate_succ,List.replicate_succ,List.replicate_succ,
      List.cons_append,List.cons_append,List.cons_append,ih]
    rfl

theorem finalShape (b : Bool) (d : Nat) :
    tape b d=zeros (index b d)++false::(if b then [true] else []) := by
  rw [split]
  cases b
  · rw [index,if_neg (by decide),show 3*d+2=3*d+1+1 by omega,more (3*d+1),List.append_assoc]
    rfl
  rfl

theorem stops (b : Bool) (d : Nat) :
    stop (read (tape b d)) (index b d)=true := by
  rw [stop,Bool.and_eq_true,Bool.not_eq_true',leading,finalShape]
  refine ⟨⟨_,rfl⟩,?_⟩
  rw [Bool.eq_false_iff,Ne,kept]
  cases b <;> decide

theorem timed (b : Bool) (d n : Nat) :
    alarm (read (tape b d)) n=true ↔ b=true ∧ n=3*d+1 := by
  rw [alarm,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨g,u⟩
    have h := uniqueStop g (stops b d)
    cases b <;> simp only [index,if_true,Bool.false_eq_true,if_false] at h <;> simp <;> omega
  rintro ⟨rfl,rfl⟩
  exact ⟨stops true d,by omega⟩

theorem checked (b : Bool) (d n : Nat) :
    report (read (tape b d)) n=true ↔ b=true ∧ n=3*d+1 := by
  constructor
  · intro g
    apply (timed ..).mp
    rw [report,one,Bool.and_eq_true,Bool.and_eq_true] at g
    rw [alarm,Bool.and_eq_true]
    exact ⟨g.1.1,g.2⟩
  rintro ⟨rfl,rfl⟩
  rw [report,Bool.and_eq_true,firstOne,decide_eq_true_eq]
  exact ⟨⟨[],split true d⟩,by omega⟩

theorem exactAlarm (b : Bool) (d : Nat) :
    Halts next Plan.pilot.marked (initial Plan.pilot.prog (tape b d)) ↔
      ∃ n, alarm (read (tape b d)) n=true := by
  rw [Window.marked]
  exact ⟨fun h => ⟨_,(timed ..).mpr ⟨h,rfl⟩⟩,fun ⟨_,h⟩ => ((timed ..).mp h).1⟩

theorem exactReport (b : Bool) (d : Nat) :
    Halts next Plan.pilot.marked (initial Plan.pilot.prog (tape b d)) ↔
      ∃ n, report (read (tape b d)) n=true := by
  rw [Window.marked]
  exact ⟨fun h => ⟨_,(checked ..).mpr ⟨h,rfl⟩⟩,fun ⟨_,h⟩ => ((checked ..).mp h).1⟩

theorem front (d : Nat) :
    Rightmost (code.row (tape true d)) (code.row (tape false d))
      (HeadPilot.q.tap (12*d+5)) := by
  let p := zeros (3*d+1)
  have pos := response p false true []
  have neg := response p false false []
  have a : band p.length true=12*d+6 := by unfold band p;rw [size];simp;omega
  have b : band p.length false=12*d+5 := by unfold band p;rw [size];simp;omega
  rw [a] at pos
  rw [b] at neg
  rw [split,split]
  have l := HeadPilot.q.decreasing (show 12*d+5<12*d+6 by omega)
  constructor
  · rw [pos.2 _ l]
    exact Ne.symm neg.1
  exact fun i hi => (pos.2 i (by omega)).trans (neg.2 i hi).symm

/-- The decision made by the fast alarm coincides with the first
possible right-half-line distinction between the two cases. -/
theorem optimal (d : Nat) :
    let t := date (3*d+1) false
    let x := code.row (tape true d)
    let y := code.row (tape false d)
    (∀ k<t, ∀ i≥(15:Int), run x k i=run y k i) ∧ FirstAt x y 15 t := by
  simp only [date,show band (3*d+1) false=12*d+5 by simp [band];omega]
  exact ⟨(earliest (front d)).1,(front d).firstAt (cross _)⟩

end Rule30.Rotor.Front.Pair.Compass.Ring.Sensor
