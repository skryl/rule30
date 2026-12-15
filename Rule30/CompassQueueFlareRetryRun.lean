import Rule30.CompassQueueFlareRetryHead

/-! An all-tick detector on all four two-bit inputs. The pulse
starts in one of two disjoint ranges, according to which visit
to the marked command first succeeded. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry
open Focus.Path (elapsed)
open Prefix (alarm)
open CTS (initial next)

variable (n : Nat) (a b : Bool)

def winner (a : Bool) := if a then 0 else 2

theorem firstReport (p : a || b) :
    let q := clock n a b
    q.RawReport [0,1] 0 (winner a) 0 ∧
    (∀ i<winner a,¬q.RawReport [0,1] 0 i 0) ∧
    q.P*elapsed program (input a b) (winner a)<11*index a b+10 := by
  refine ⟨(report n a b _).mpr ?_,?_,?_⟩
  · cases a <;> cases b <;> first | decide | contradiction
  · intro i e h
    have u := (report n a b i).mp h
    cases a <;> dsimp [winner] at e <;> first | omega | simp at u;omega
  rw [show (clock n a b).P=2 from rfl]
  cases a <;> cases b <;> first | decide | contradiction

theorem response (t : Nat) :
    let q := clock n a b
    first (board n a b) t ↔
      (q.Mark 2 0 (q.row 0) ∧ t=194+11*b.toNat+26*n) ∨
      (¬q.Mark 2 0 (q.row 0) ∧ q.Mark 2 0 (q.row (last a b)) ∧ t=4451+26*n) := by
  dsimp only
  rw [(firstTrial n a b).2.1,(secondTrial n a b).2]
  cases a <;> cases b
  · exact iff_of_false (fun h => negative n h.rings) (by simp)
  · simp only [Bool.false_eq_true,false_and,not_false_eq_true,true_and,false_or]
    exact ⟨fun h => h.unique (later n),by rintro rfl;exact later n⟩
  · have v := (earlier n).1
    simp [Bool.toNat]
    exact ⟨fun h => h.unique v,by rintro rfl;exact v⟩
  have v := (earlier n).2
  simp [Bool.toNat]
  exact ⟨fun h => h.unique v,by rintro rfl;exact v⟩

def answer : Couple.Answer target where
  w := input a b
  clock := clock n a b
  loaded := loaded n a b
  launched := rfl
  sound h := (observer n a b).mpr ((verdict n a b).mp h)
  answer h := by
    have p := (observer n a b).mp h
    obtain ⟨r,_,e⟩ := firstReport n a b p
    refine ⟨winner a,time n a b,r,?_,positive n a b p⟩
    exact Nat.lt_trans e (by unfold time;omega)

theorem starts : (Couple.Answer.simulation target).Rel
    (initial program (input a b)) ((code n).row (input a b)) := by
  rw [placed]
  exact (answer n a b).initRel

theorem correct : Halts next target.marked (initial program (input a b)) ↔
    alarm.eventually ((code n).row (input a b)) :=
  (Couple.Answer.simulation target).correct (starts n a b)

theorem vacant : ∀ t,¬alarm.fires (run ((code n).row []) t) := by
  have e : (code n).row []=board n false false := Rounds.encoded ..
  rw [e]
  exact fun t h => negative n ⟨t,(Prefix.fires _).mp h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry
