import Rule30.Quad.ShuttleChoice

/-!
Repeat the two stages with one fixed ultimately periodic left half.
At zero stride every operation recurs at the same physical sites.
At stride one, writable transfers occur arbitrarily far beyond the
finite initial data in this very orbit.
-/
namespace Rule30.Quad.Shuttle
open Compact (Suffix)
open Radial (nor)

def seed (p q : Stage) (d a : Nat) : Row := fun i =>
  if i≤0 then wire p q d (-i).toNat else a.testBit (i-1).toNat

theorem prepared (p q : Stage) (d a : Nat) : Ready (seed p q d a) 0 p q d := by
  intro i
  rw [seed,if_pos (by omega),show (-(0-↑i:Int)).toNat=i by omega]

theorem initial (p q : Stage) (d a : Nat) : Suffix (seed p q d a) 1 a := by
  intro i
  rw [seed,if_neg (by omega),show (1+↑i-1:Int).toNat=i by omega]

theorem blank (p q : Stage) (d a : Nat) (i : Int) (hi : 2+↑a.log2≤i) :
    seed p q d a i=false := by
  rw [seed,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (show 0<2 by decide) (by omega)))

theorem tail (p q : Stage) (d : Nat) :
    ∃ u k : Nat, 0<k ∧ u+k≤(circuit p q d).state.count ∧ ∀ a : Nat,
      (∀ i≤-(u:Int), seed p q d a (i-k)=seed p q d a i) ∧
      ∀ i : Int, i≥2+↑a.log2 → seed p q d a i=false := by
  obtain ⟨u,k,pos,bnd,h⟩ := (circuit p q d).periodic
  refine ⟨u,k,pos,bnd,fun a => ⟨?_,blank _ _ _ _⟩⟩
  intro i hi
  rw [seed,seed,if_pos (by omega),if_pos (by omega),
    show (-(i-↑k)).toNat=(-i).toNat+k by omega]
  exact h _ (by omega)

def period (p q : Stage) (d : Nat) := p.duration d+q.duration d
def epoch (x : Row) (p q : Stage) (d k : Nat) := run x (k*period p q d)
def origin (j : Int) (d k : Nat) := j+↑(k*(d+d))

variable {p q : Stage} {d : Nat} {j : Int} {x : Row}

theorem Ready.all (h : Ready x j p q d) (k : Nat) :
    Ready (epoch x p q d k) (origin j d k) p q d := by
  induction k with
  | zero => simpa [epoch,origin,run] using h
  | succ k ih =>
    have u := ih.commit.1.commit.1
    rw [epoch,Nat.succ_mul,period,run_add,run_add,
      show origin j d (k+1)=origin j d k+↑d+↑d by unfold origin; rw [Nat.succ_mul]; omega]
    exact u

theorem Ready.both (h : Ready x j p q d) (k : Nat) :
    let y := epoch x p q d k
    let i := origin j d k
    Ready y i p q d ∧ Ready (run y (p.duration d)) (i+↑d) q p d ∧
    run y (period p q d) (i+↑d+↑d+1)=
      nor (nor (y (i+1)) (operand y i p d))
        (operand (run y (p.duration d)) (i+↑d) q d) := by
  have u := h.all k
  refine ⟨u,u.commit.1,?_⟩
  dsimp only
  rw [period,run_add,u.commit.1.commit.2,u.commit.2]

theorem Ready.atLeastOne (h : Ready x j p q d) :
    Live (run x (p.access d)) j p q d ∨
    (¬Writable (run x (p.access d)) j p q d ∧
      Live (run x (p.duration d+q.access d)) (j+↑d) q p d) := by
  cases e : x (j+1)
  · exact .inl (h.live e)
  exact .inr (h.skip e)

/-- One pass at fixed home 1, repeated for arbitrary k. -/
theorem stationary (p q : Stage) (a k : Nat) :
    let x := epoch (seed p q 0 a) p q 0 k
    Ready x 0 p q 0 ∧
    run x p.store (p.slot 0+1)=x 1 ∧
    run x p.restore 1=x 1 ∧
    Selection (run x p.store) 0 p q 0 (x 1) ∧
    Outcome (run x (p.access 0)) 0 p q 0 (nor (x 1) (operand x 0 p 0)) ∧
    Ready (run x (period p q 0)) 0 p q 0 := by
  have h := (prepared p q 0 a).all k
  rw [show origin 0 0 k=0 by simp [origin]] at h
  refine ⟨h,h.store.2,h.restore.2,h.selected,h.outcome,?_⟩
  rw [period,run_add]
  exact h.commit.1.commit.1

/-- Each pass offers at least one physically writable transfer,
including its following archive, reload and next control bit.
Each coordinate shown can be chosen past the initial data. -/
theorem expanding (p q : Stage) (a : Nat) (bound : Int) :
    let x := seed p q 1 a
    ∃ t : Nat, ∃ j : Int, ∃ u v : Stage,
      bound<j ∧ (∀ i≥j, x i=false) ∧
      ((u=p ∧ v=q) ∨ (u=q ∧ v=p)) ∧
      Ready (run x t) j u v 1 ∧
      Live (run x (t+u.access 1)) j u v 1 := by
  let k := bound.toNat+a.log2+2
  let j := origin 0 1 k
  have e : bound<j ∧ 2+↑a.log2≤j := by unfold j origin k; omega
  have h := (prepared p q 1 a).all k
  rcases h.atLeastOne with l|r
  · refine ⟨k*period p q 1,j,p,q,e.1,fun i hi => blank _ _ _ _ _ (by omega),
      .inl ⟨rfl,rfl⟩,h,?_⟩
    rw [run_add]
    exact l
  refine ⟨k*period p q 1+p.duration 1,j+1,q,p,by omega,
    fun i hi => blank _ _ _ _ _ (by omega),.inr ⟨rfl,rfl⟩,?_,?_⟩
  · rw [run_add]
    exact h.commit.1
  rw [Nat.add_assoc,run_add]
  exact r.2

end Rule30.Quad.Shuttle
