import Rule30.WatchCounter

/-!
A single ungated word trajectory controls the first alarm at every
initial depth. Count only blocks from the initial padding. Newly
generated blocks stay in the word. When that word is odd, it needs
one more initial block for the next physical pass to be silent.
-/
namespace Rule30.Watched.Control.Edge.Descent

def cost (x : Nat) : Nat := (x.testBit 0).toNat

def drift (x : Nat) := pass (if x.testBit 0 then block x else x)

def word (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => drift (word x t)

def spent (x : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => spent x t + cost (word x t)

variable {x n t : Nat}

theorem unit (x : Nat) : cost x ≤ 1 := by
  unfold cost
  cases x.testBit 0 <;> decide

theorem one {x n : Nat} (h : cost x ≤ n) :
    Gap (seed (n,x)) 4 (seed (n-cost x, drift x)) := by
  have safe : ¬stop (n,x) := by
    rintro ⟨hn,hx⟩
    change n=0 at hn
    change x.testBit 0=true at hx
    simp [cost,hx,hn] at h
  have eq : seed (advance (n,x))=seed (n-cost x,drift x) := by
    rw [seed,word_step safe]
    change state 0 (pass (packed n x)) = state 0 (packed (n-cost x) (drift x))
    cases b : x.testBit 0 with
    | false => simp [drift,cost,b,carry b]
    | true =>
      have pos : 0<n := by simpa [cost,b] using h
      rw [show packed n x = packed (n-1) (block x) by
        rw [show n=n-1+1 by omega,add_depth]
        simp [packed]]
      simp [drift,cost,b,carry (blank x)]
  rw [←eq]
  exact step safe

theorem track (h : spent x t ≤ n) :
    Gap (seed (n,x)) (4*t) (seed (n-spent x t, word x t)) := by
  induction t with
  | zero =>
    rw [spent,word,Nat.sub_zero,Nat.mul_zero]
    exact Gap.refl _
  | succ t ih =>
    rw [spent] at h
    rw [Nat.mul_succ,spent,word,←Nat.sub_sub]
    exact (ih (by omega)).trans (one (by omega))

theorem crossing (h : n < spent x t) :
    ∃ j<t, spent x j=n ∧ (word x j).testBit 0=true := by
  induction t with
  | zero => simp [spent] at h
  | succ t ih =>
    by_cases earlier : n < spent x t
    · obtain ⟨j,hj,r⟩ := ih earlier
      exact ⟨j,by omega,r⟩
    rw [spent] at h
    have pos : cost (word x t)=1 := by have := unit (word x t);omega
    refine ⟨t,by omega,by omega,?_⟩
    cases e : (word x t).testBit 0 <;> simp_all [cost]

theorem by_pass (x n t : Nat) :
    (∃ j<4*t, alarm.fires (run (seed (n,x)) j)) ↔ n<spent x t := by
  constructor
  · rintro ⟨j,lt,fire⟩
    exact Nat.lt_of_not_ge fun h => (track h).silent _ lt fire
  intro h
  obtain ⟨j,hj,r,b⟩ := crossing h
  have g := track (Nat.le_of_eq r)
  exact ⟨4*j,by omega,by rw [g.eq,gate];exact ⟨by simp [r],b⟩⟩

theorem first (x n t : Nat) :
    First (seed (n,x)) t ↔
      ∃ j, t=4*j ∧ spent x j=n ∧ (word x j).testBit 0=true := by
  have stopAt {j : Nat} (e : spent x j=n) (b : (word x j).testBit 0=true) :
      First (seed (n,x)) (4*j) :=
    (track (Nat.le_of_eq e)).report ((gate _).mpr ⟨by simp [e],b⟩)
  constructor
  · intro ht
    obtain ⟨j,_,e,b⟩ := crossing ((by_pass x n (t+1)).mp ⟨t,by omega,ht.1⟩)
    have hj := stopAt e b
    have lo : ¬t<4*j := fun h => hj.2 _ h ht.1
    have hi : ¬4*j<t := fun h => ht.2 _ h hj.1
    exact ⟨j,by omega,e,b⟩
  rintro ⟨j,rfl,e,b⟩
  exact stopAt e b

theorem reports (x n : Nat) :
    alarm.eventually (seed (n,x)) ↔ ∃ t, n < spent x t := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t+1,(by_pass x n (t+1)).mp ⟨t,by omega,h⟩⟩
  rintro ⟨t,h⟩
  obtain ⟨j,_,f⟩ := (by_pass x n t).mpr h
  exact ⟨j,f⟩

theorem earlier {m : Nat} (lt : m<n) (h : First (seed (n,x)) t) :
    ∃ u<t, First (seed (m,x)) u := by
  obtain ⟨j,rfl,e,_⟩ := (first x n t).mp h
  obtain ⟨i,lt',p,b⟩ := crossing (show m < spent x j by omega)
  exact ⟨4*i,by omega,(first _ _ _).mpr ⟨i,rfl,p,b⟩⟩

/-- A local inequality suffices regardless of how long a trajectory
spends between successive decreases. -/
theorem potential (rank : Nat → Nat)
    (check : ∀ y, cost y + rank (drift y) ≤ rank y) (x t : Nat) :
    spent x t + rank (word x t) ≤ rank x := by
  induction t with
  | zero => simp [word,spent]
  | succ t ih =>
    rw [spent,word,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (check _) _) ih

theorem silent (rank : Nat → Nat)
    (check : ∀ y, cost y + rank (drift y) ≤ rank y) (h : rank x ≤ n) :
    ¬alarm.eventually (seed (n,x)) := by
  rw [reports]
  rintro ⟨t,ht⟩
  have := potential rank check x t
  omega

end Rule30.Watched.Control.Edge.Descent
