import Rule30.WatchHeadCanalCompareGeometry

/-! The detector has no input describing the decision time, positions
or comparison. It watches the same adjacent pair at every tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare

variable {x : Row} {b : Int} {k d : Nat} {a : Bool}

theorem lift (p : trace x b 0 k) (q : Outcome (run x k) b a d) :
    Outcome x b a (k+d) := by
  cases a with
  | false => exact p.off q
  | true =>
    intro n
    have f := q n
    rw [Nat.add_assoc]
    refine ⟨by rw [run_add];exact f.1,?_⟩
    intro i l
    by_cases e : i<k
    · exact p.dark n i e
    rw [show i=k+(i-k) by omega,run_add]
    exact f.2 _ (by omega)

def Decision (x : Row) (a : Bool) (d : Nat) : Prop :=
  if a then Watched.Control.First x d else ¬Watched.alarm.eventually x

theorem Decision.event (h : Decision x a d) :
    Watched.alarm.eventually x ↔ a=true := by
  cases a with
  | true => exact ⟨fun _ => rfl,fun _ => ⟨d,h.1⟩⟩
  | false => exact ⟨fun p => False.elim (h p),fun q => False.elim (Bool.false_ne_true q)⟩

theorem receive (q : Outcome x (origin k) a d) : Decision x a (d+1677*k) := by
  rw [show origin k=site (13*k) by unfold origin site;omega] at q
  cases a with
  | false => exact absent q
  | true =>
    rw [show 1677*k=129*(13*k) by omega]
    exact fires (q (13*k))


def result (o : Op) (m n : Nat) :=
  match o with
  | .eq => decide (m=n)
  | .ne => decide (m≠n)
  | .gt => decide (m>n)

def arrival : Op → Nat
  | .eq => 154
  | .ne => 115
  | .gt => 206

def time (o : Op) (m n : Nat) := arrival o+1677*min m n
def location (o : Op) (m n : Nat) := look o (origin (min m n))

theorem evaluated (o : Op) (m n : Nat) : truth o (which m n)=result o m n := by
  unfold which
  split
  · cases o <;> simp [truth,result] <;> omega
  split <;> cases o <;> simp [truth,result] <;> omega

theorem recognized (o : Op) (m n : Nat) :
    Decision (board o m n) (result o m n) (time o m n) := by
  obtain ⟨p,_,g,_⟩ := contact (earliest o m n)
  have h := receive (lift p g)
  rw [←evaluated]
  generalize which m n=s at *
  have v := (bounds o s false).1
  rw [duration, Nat.add_sub_of_le v] at h
  cases o <;> cases s <;> exact h

theorem reports (o : Op) (m n : Nat) :
    Watched.alarm.eventually (board o m n) ↔ result o m n=true :=
  (recognized o m n).event

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare
