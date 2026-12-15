import Rule30.WatchHeadCanalRepetition

/-! Permit fresh arbitrary interference on every tick strictly east
of the protected interval, even during transfer and in the infinite
negative case. The rows inside the interval obey literal Rule 30. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Repetition
variable {a b c : Bool} {d j : Int} {x z : Row} {y : Nat → Row} {s n t k : Nat}

def Follows (y : Nat → Row) (d : Int) :=
  ∀ t i, i ≤ d+228 → y (t+1) i = step (y t) i

def Start (y : Nat → Row) (d : Int) (a b c : Bool) :=
  ∀ i ≤ d+228, y 0 i = board d a b c i

theorem ordinary (z : Row) (d : Int) : Follows (run z) d := fun _ _ _ => rfl

theorem Follows.replay (f : Follows y d) (u : ∀ i ≤ d+228, y s i=x i)
    (t : Nat) (i : Int) (h : i+↑t ≤ d+228) : y (s+t) i = run x t i := by
  induction t generalizing i with
  | zero => exact u _ (by omega)
  | succ t ih =>
    rw [←Nat.add_assoc,f _ _ (by omega),run,step,step,ih _ (by omega),
      ih _ (by omega),ih _ (by omega)]

theorem Follows.clear (f : Follows y d) (u : ∀ i ≤ d+228, y s i=x i)
    (h : ¬hit (run x t) j) (l : j+1+↑t ≤ d+228) : ¬hit (y (s+t)) j := by
  rw [hit,f.replay u t _ (by omega),f.replay u t _ l]
  exact h

theorem Follows.sent (f : Follows y d) (u : ∀ i ≤ d+228, y s i=x i)
    (h : Pulse (run x t) j) (l : j+16+↑t ≤ d+228) : Pulse (y (s+t)) j := by
  constructor
  · intro i
    rw [f.replay u t _ (by omega),h.1]
  intro i m
  rw [f.replay u t _ (by omega)]
  exact h.2 i m

theorem Follows.held (f : Follows y d) (u : ∀ i ≤ d+228, y s i=x i)
    (h : Locked (run x t) j k) (l : j+11+↑t ≤ d+228) : Locked (y (s+t)) j k := by
  obtain ⟨v,z,q,e⟩ := h
  constructor
  · intro i
    rw [f.replay u t _ (by omega),v]
  refine ⟨z,q,?_⟩
  intro i m
  rw [f.replay u t _ (by omega)]
  exact e i m

structure Receipt (y : Nat → Row) (j : Int) (k : Nat) : Prop where
  arrived : Pulse (y k) j
  early : ∀ n : Nat, ∀ t < k, ¬hit (y t) (j-41*↑n)

theorem Receipt.first (h : Receipt y j k) :
    hit (y k) j ∧ ∀ t < k, ¬hit (y t) j := ⟨h.arrived.now,by simpa using h.early 0⟩

theorem Receipt.next (h : Receipt y j k) (f : Follows y d) (w : j ≤ d) :
    Receipt y (j-41) (k+129) := by
  have u : ∀ i ≤ d+228, y k i=y k i := fun _ _ => rfl
  obtain ⟨a,r⟩ := h.arrived.transfer
  refine ⟨f.sent u r (by omega),?_⟩
  intro m v e
  by_cases l : v < k
  · rw [show j-41-41*↑m=j-41*↑(m+1:Nat) by omega]
    exact h.early _ _ l
  rw [show v=k+(v-k) by omega]
  exact f.clear u (a.dark m (v-k) (by omega)) (by omega)

theorem Follows.recover (f : Follows y d) (u : Start y d a b c)
    (v : Within true a b c) (n : Nat) : Receipt y (d-41*↑n) (sendsAt n) := by
  induction n with
  | zero =>
    obtain ⟨h,e⟩ := launch d v.recovers
    rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero,sendsAt,Nat.mul_zero,Nat.add_zero]
    have r := f.sent (s:=0) u e (by omega)
    rw [Nat.zero_add] at r
    refine ⟨r,?_⟩
    intro m i l
    have g := f.clear (s:=0) u (h.dark m i l) (by omega)
    rwa [Nat.zero_add] at g
  | succ n ih =>
    rw [show d-41*↑(n+1:Nat)=d-41*↑n-41 by omega,
      show sendsAt (n+1)=sendsAt n+129 by unfold sendsAt; omega]
    exact ih.next f (by omega)

theorem Follows.sealed (f : Follows y d) (u : Start y d a b c)
    (v : Within false a b c) (n : Nat) : Locked (y (217+n)) d (11+217+n) := by
  induction n with
  | zero =>
    have q := f.held (s:=0) u (lock d v.recovers).2 (by omega)
    rwa [Nat.zero_add] at q
  | succ n ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc]
    have r : Locked (run (y (217+n)) 1) d (11+217+n+1) := ih.step.2
    exact f.held (s:=217+n) (fun _ _ => rfl) r (by omega)

theorem Follows.quiet (f : Follows y d) (u : Start y d a b c)
    (v : Within false a b c) (n t : Nat) : ¬hit (y t) (d-41*↑n) := by
  by_cases h : t<217
  · have e := f.clear (s:=0) u ((lock d v.recovers).1.dark n t h) (by omega)
    rwa [Nat.zero_add] at e
  have e := (f.sealed u v (t-217)).forever n 0
  rwa [Nat.add_sub_of_le (by omega : 217 ≤ t),run] at e

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Repetition
