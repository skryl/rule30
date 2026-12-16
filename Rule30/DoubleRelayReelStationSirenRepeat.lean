import Rule30.DoubleRelayReelStationSirenEdit

/-! Both fixed detectors identify exactly the successfully delivered
four-cell flags, even in a history with arbitrarily many losses. A burst
of m losses gives m genuine repeats and then infinitely many receipts. -/
namespace Rule30.DoubleRelay.Reel.Station.Siren
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def burst (m : Nat) : Faults := fun n => decide (n<m)

variable {x : Row} {i n t : Nat} {b : Bool} {f : Faults}

theorem allVisits (g : Live x busy i high true) (l : n<hops b) :
    get (attempt x b (period*n+12205))=flag ↔ n=0 ∧ b=false := by
  cases b
  · change n<3 at l
    change get (run x (period*n+12205))=flag ↔ _
    rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl
    · exact iff_of_true (receiver g.ready) ⟨rfl,rfl⟩
    · rw [Nat.mul_one,run_add,receiver g.next.ready]
      simp only [busy];decide
    rw [show period*2=period+period by omega,run_add,run_add,receiver g.next.next.ready]
    simp only [busy];decide
  · change n<2 at l
    rw [attempt,if_pos rfl,trial,if_neg (by omega)]
    rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
    · rw [show period*0+12205-102=12103 by rfl,(lost g.ready).2]
      decide
    rw [show period*1+12205-102=12126+12205 by rfl,run_add,←reset,(recover g).2.1]
    decide

theorem transport (g : Live x busy i high true) (f : Faults) (k : Nat) :
    observed (course x f 0) (moment k) ↔ get (course x f 0 (period*k+12205))=flag := by
  obtain ⟨n,a,b⟩ := cover f (period*k)
  rw [rounds] at a
  rw [date,rounds,span] at b
  have q : counted f n≤k := by unfold period at a;omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le q
  have l : u<hops (f n) := by unfold period at b;omega
  have r : period*u+12205≤span (f n) := by unfold span period;omega
  have s : period*u+910<span (f n) := by omega
  rw [moment,Nat.mul_add,←rounds,Nat.add_assoc,Nat.add_assoc,
    (reading g s).1,segment x r,allVisits (every g f n) l]
  apply and_congr_left
  intro _
  unfold period
  omega

theorem delivered (g : Live x busy i high true) (f : Faults) (t : Nat) :
    observed (course x f 0) t ↔ ∃k,t=moment k ∧ get (course x f 0 (period*k+12205))=flag := by
  constructor
  · intro e
    obtain ⟨n,w,_⟩ := (alarms g f t).1.mp e
    have a : t=moment (counted f n) := by rw [moment,←rounds,w]
    rw [a] at e
    exact ⟨_,a,(transport g f _).mp e⟩
  rintro ⟨k,rfl,d⟩
  exact (transport g f k).mpr d

theorem timing (m n : Nat) : date (burst m) n=24456*min m n+36684*(n-m) := by
  induction n with
  | zero => simp [date]
  | succ n ih =>
    rw [date,ih]
    by_cases a : n<m
    · rw [show burst m n=true from decide_eq_true a,show span true=24456 by rfl]
      omega
    rw [show burst m n=false from decide_eq_false a,show span false=36684 by rfl]
    omega

theorem starts (m t : Nat) : sound (burst m) t ↔ ∃k,t=24456*m+36684*k+910 := by
  constructor
  · rintro ⟨n,e,a⟩
    have q : m≤n := by simpa [burst] using a
    rw [timing] at e
    exact ⟨n-m,by omega⟩
  rintro ⟨k,e⟩
  exact ⟨m+k,by rw [timing];omega,by simp [burst]⟩

theorem repeats (g : Live x busy i high true) (m t : Nat) :
    (observed (course x (burst m) 0) t ↔ ∃k,t=24456*m+36684*k+910) ∧
    (lamp.fires (course x (burst m) 0 t) ↔ ∃k,t=24456*m+36684*k+910) :=
  ⟨(alarms g _ t).1.trans (starts m t),(alarms g _ t).2.trans (starts m t)⟩

theorem first (g : Live x busy i high true) (m : Nat) :
    observed (course x (burst m) 0) (24456*m+910) ∧
      ∀t,t<24456*m+910 → ¬observed (course x (burst m) 0) t := by
  refine ⟨(repeats g m _).1.mpr ⟨0,by omega⟩,?_⟩
  intro t l w
  obtain ⟨k,e⟩ := (repeats g m t).1.mp w
  omega

theorem natural (r : Row) (t : Nat) :
    (watch (issue r) t ↔ ∃k,t=36684*k+910) ∧
    (lamp.fires (run (issue r) t) ↔ ∃k,t=36684*k+910) := by
  have a := repeats (start busy high true r) 0 t
  have e : burst 0=fun _ => false := by funext j;simp [burst]
  simp only [e,observed,unedited,Nat.mul_zero,Nat.zero_add] at a
  exact a

end Rule30.DoubleRelay.Reel.Station.Siren
