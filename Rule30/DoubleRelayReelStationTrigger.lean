import Rule30.DoubleRelayReelStationDetector

/-!
Start in 100 and admit n low digits, two high digits, then low forever.
At visit n+2 the three physically generated inputs are 111. From then
on every visit marks. Each one-site input edit at that visit instead
stays quiet forever on the same western program.
-/
namespace Rule30.DoubleRelay.Reel.Station
open Nand (Pair)
open Feed (Digit Stream update)
set_option Elab.async false

def arm (n : Nat) : Stream := fun i => decide (i=n ∨ i=n+1)
def delay (n : Nat) := period*(n+2)
def idle : Pair := (true,false)
def high : Pair := (true,true)
def initial (n : Nat) (r : Row) := seed (arm n) idle false r

variable {x : Row} {p : Pair} {f : Stream} {i n k : Nat} {c : Bool}

theorem markedAt (h : Live x f i p c) : marked x 0 ↔ (update p c).1=false := by
  change run x 12 1=true ↔ _
  rw [h.ready.contact]
  simp

theorem shifted (x : Row) (k j : Nat) :
    marked x (k+j) ↔ marked (run x (period*k)) j := by
  rw [marked,marked,Nat.mul_add,Nat.add_assoc,run_add]

theorem lock (h : Live x f i p c) (low : ∀ k, i≤k → f k=false) (j : Nat) :
    marked x j ↔ (update p c).1=false := by
  induction j generalizing x i p c with
  | zero => exact markedAt h
  | succ j ih =>
    rw [show j+1=1+j by omega,shifted]
    have a := ih h.next (fun k l => low k (by omega))
    rw [low i (by omega)] at a
    have e (u : Pair) : (update u false).1=u.1 := by
      obtain ⟨a,b⟩ := u
      decide +revert +kernel
    rw [e] at a
    exact a

theorem afterArm (n : Nat) : ∀ k,n+2≤k → arm n k=false := by
  intro k l
  simp [arm,show k≠n by omega,show k≠n+1 by omega]

theorem startIdle (n : Nat) (r : Row) : Live (initial n r) (arm n) 0 idle false := start _ _ _ _

theorem wait (h : Live x (arm n) 0 idle false) (l : k≤n) :
    Live (run x (period*k)) (arm n) k idle false := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have z := (ih (by omega)).next
    rw [show arm n k=false by simp [arm,show k≠n by omega,show k≠n+1 by omega]] at z
    rw [Nat.mul_succ,run_add]
    exact z

theorem once (h : Live x (arm n) 0 idle false) :
    Live (run x (period*(n+1))) (arm n) (n+1) idle true := by
  have a := (wait h (Nat.le_refl n)).next
  rw [show arm n n=true by simp [arm]] at a
  rw [Nat.mul_succ,run_add]
  exact a

theorem generated (h : Live x (arm n) 0 idle false) :
    Live (run x (delay n)) (arm n) (n+2) high true := by
  have a := (once h).next
  rw [show arm n (n+1)=true by simp [arm]] at a
  rw [delay,show period*(n+2)=period*(n+1)+period by unfold period;omega,run_add]
  exact a

theorem markedFrom (h : Live x (arm n) 0 idle false) (k : Nat) :
    marked x k ↔ n+2≤k := by
  by_cases l : n+2≤k
  · have e := (lock (generated h) (afterArm n) (k-(n+2))).mpr (by rfl)
    rw [delay,← shifted x (n+2) _,Nat.add_sub_of_le l] at e
    exact iff_of_true e l
  · have e : ¬marked x k := by
      by_cases a : k≤n
      · have z := (not_congr (markedAt (wait h a))).mpr (by decide)
        rwa [← shifted x k 0,Nat.add_zero] at z
      · have z := (not_congr (markedAt (once h))).mpr (by decide)
        rw [← shifted x (n+1) 0,Nat.add_zero] at z
        rwa [show k=n+1 by omega]
    exact iff_of_false e l

theorem recurring (h : Live x (arm n) 0 idle false) (t : Nat) :
    lamp.fires (run x t) ↔ ∃ k,n+2≤k ∧ t=moment k := by
  rw [h.detect]
  apply exists_congr
  intro k
  rw [markedFrom h,and_comm]

theorem firstAlarm (h : Live x (arm n) 0 idle false) :
    watch x (delay n+910) ∧ ∀ t, t<delay n+910 → ¬watch x t := by
  constructor
  · exact (h.equivalent _).mp ((recurring h _).mpr ⟨n+2,by omega,rfl⟩)
  intro t l e
  obtain ⟨k,a,b⟩ := (recurring h t).mp ((h.equivalent t).mpr e)
  unfold moment delay period at *
  omega

theorem switched (g : Live x (arm n) (n+2) high true) (j : Digit) (k : Nat) :
    ¬marked (j.edit x) k := by
  rw [lock (g.edit j) (afterArm n)]
  cases j <;> decide

theorem silent (h : Live x (arm n) 0 idle false) (j : Digit) (t : Nat) :
    let y := j.edit (run x (delay n))
    ¬lamp.fires (run y t) ∧ ¬watch y t := by
  have a := (generated h).edit j
  have e : ¬ ∃ k, t=moment k ∧ marked (j.edit (run x (delay n))) k := by
    rintro ⟨k,_,b⟩
    exact switched (generated h) j k b
  exact ⟨fun l => e ((a.detect t).mp l),fun l => e ((a.heard t).mp l)⟩

end Rule30.DoubleRelay.Reel.Station
