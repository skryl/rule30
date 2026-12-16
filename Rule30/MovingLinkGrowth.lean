import Rule30.MovingLinkTwice

/-! The first times the full links exist are earlier than the
phase-aligned checks at ticks 53 and 106. This proof examines
every intervening tick. -/
namespace Rule30.MovingLink.Course
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

variable {x : Row} {d : Int} {b : Bool} {p t : Nat}

private theorem offset (t n i : Nat) : ground t (41*n+i)=ground (t+n) i := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [show 41*(n+1)+i=41*n+i+41 by omega,ground,skew]
    exact (ih (t+1)).trans (by rw [show t+1+n=t+(n+1) by omega])

theorem extend (n : Nat) (h : Lower x d (p+n)) :
    Lower x (d+41*↑n) p ↔
    ∀ i : Fin (41*n), x (d+1+↑i.val)=ground p (41*n-1-i.val) := by
  constructor
  · intro v i
    rw [show d+1+↑i.val=d+41*↑n-↑(41*n-1-i.val:Nat) by omega,v]
  intro v i
  by_cases q : i<41*n
  · have a := v ⟨41*n-1-i,by omega⟩
    dsimp only at a
    rw [show d+1+↑(41*n-1-i:Nat)=d+41*↑n-↑i by omega,
      show 41*n-1-(41*n-1-i)=i by omega] at a
    exact a
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=41*n+j := ⟨i-41*n,by omega⟩
  rw [offset,show d+41*↑n-↑(41*n+j:Nat)=d-↑j by omega,h]

private def fit (n p z : Nat) :=
  decide (∀ i : Fin (41*n), z.testBit i.val=ground p (41*n-1-i.val))

private def observe (t z : Nat) :=
  (fit 1 (t-1) z==decide (18≤t)) && (fit 2 (t-2) z==decide (66≤t))

private def schedule : Nat → Nat → Nat → Bool
  | 0,t,z => observe t z
  | k+1,t,z => observe t z && (clock t || !z.testBit 0) &&
      schedule k (t+1) (Watched.tick (clock t) z)

private theorem prefixAt {i k z : Nat} (g : schedule k t z=true) (l : i≤k) :
    inspect observe i t z=true := by
  induction k generalizing i t z with
  | zero => rw [show i=0 by omega]; exact g
  | succ k ih =>
    rw [schedule,Bool.and_eq_true,Bool.and_eq_true] at g
    cases i with
    | zero => exact g.1.1
    | succ i =>
      rw [inspect,g.1.2,ih g.2 (by omega : i≤k)]
      rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem table : ∀ v : Bool, schedule 106 11 (input v)=true :=
  by decide +kernel

private theorem aligned {n z : Nat} (h : Lower x d (p+n))
    (q : Packet.Has x (d+1) (41*n) z) :
    Lower x (d+41*↑n) p ↔ fit n p z=true := by
  rw [extend n h,fit,decide_eq_true_eq]
  exact ⟨fun a i => (q _ i.isLt).trans (a i),
    fun a i => (q _ i.isLt).symm.trans (a i)⟩

theorem built (h : Supply x d 269 (input b)) (l : t≤106) :
    (Lower (run x t) (d+41) (10+t) ↔ 7≤t) ∧
    (Lower (run x t) (d+82) (9+t) ↔ 55≤t) := by
  obtain ⟨a,z,g,e⟩ := inspected (prefixAt (table b) l) d
  have r := (h.clean (by omega) a).2
  have q (n : Nat) (v : n≤2) : Packet.Has (run x t) (d+1) (41*n) z := by
    intro i u
    rw [h.replay _ _ (by omega),e,upper]
  rw [observe,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,
    show 11+t-1=10+t by omega,show 11+t-2=9+t by omega] at g
  constructor
  · rw [show d+41=d+41*↑(1:Nat) by omega,
      aligned (r.phase (u:=10+t+1) (by omega)) (q 1 (by decide)),g.1,decide_eq_true_eq]
    omega
  rw [show d+82=d+41*↑(2:Nat) by omega,
    aligned (r.phase (u:=9+t+2) (by omega)) (q 2 (by decide)),g.2,decide_eq_true_eq]
  omega

end Rule30.MovingLink.Course
