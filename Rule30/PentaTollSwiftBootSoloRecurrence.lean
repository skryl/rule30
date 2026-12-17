import Rule30.PentaTollSwiftBootSoloCadence

/-! Unbounded memory, arbitrarily late reports, and failure of
eventual periodicity of the raw site-3 column all follow from
ordered pickups for the transfer queue. No oracle is needed to
recognize the report or choose the sampling times. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Transfer
open Down (q zero)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def Infinite (x : Row) (b : Nat) :=
  ∀i,(pending x 0 (word 0 b) i).head?=some (seen x i)

def Periodic (f : Nat → Bool) :=
  ∃m p,0<p ∧ ∀i,m≤i → f (i+p)=f i

variable {x : Row} {b : Nat}

theorem Infinite.prefix (v : Infinite x b) (k : Nat) :
    Valid x 0 (word 0 b) k := fun i _=>by rw [Nat.zero_add];exact v i

theorem Infinite.reports (h : Live x) (v : Infinite x b) (n : Nat) :
    report x (date b n) (gap (b+4*n)) := by
  have g := cadence h (Down.initial x) (v.prefix (date b (n+1)))
  rw [Nat.zero_add] at g
  exact g

theorem Infinite.size (h : Live x) (v : Infinite x b) (n : Nat) :
    (pending x 0 (word 0 b) (date b n)).length=b+4*n+4 := by
  rw [(atDate h (Down.initial x) (v.prefix (date b n))).2,Transfer.size]
  unfold width
  omega

theorem Infinite.late (h : Live x) (v : Infinite x b) (t : Nat) :
    ∃j,t≤69537*j+348 ∧ run x (69537*j+348) 3=true ∧ run x (69537*(j+1)+348) 3=true := by
  have := after b t
  exact ⟨date b t,by omega,Bool.and_eq_true_iff.mp (v.reports h t).1⟩

theorem Infinite.aperiodic (h : Live x) (v : Infinite x b) :
    ¬Periodic (zero x) := by
  rintro ⟨m,p,l,g⟩
  let n := m+p
  let j := date b n
  have r := v.reports h n
  have a : m≤j := by have := after b n;unfold j n at *;omega
  have f : alarm x (j+p)=true := by
    rw [alarm,g j a,show j+p+1=j+1+p by omega,g (j+1) (by omega)]
    exact r.1
  have u : p<gap (b+4*n) := by have := large (b+4*n);unfold n at *;omega
  exact Bool.false_ne_true ((r.2 p l u).symm.trans f)

theorem sampled (x : Row) (h : Periodic (fun i=>run x i 3)) : Periodic (zero x) := by
  obtain ⟨m,p,l,g⟩ := h
  dsimp only at g
  have z (t : Nat) (u : m≤t) (k : Nat) : run x (t+k*p) 3=run x t 3 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,g _ (by omega),ih]
  refine ⟨m,p,l,?_⟩
  intro i u
  rw [Down.zero,Down.zero,Nat.mul_add,
    show 69537*i+69537*p+348=69537*i+348+69537*p by omega]
  exact z _ (by omega) _

theorem Infinite.column (h : Live x) (v : Infinite x b) :
    ¬Periodic (fun i=>run x i 3) := fun r=>v.aperiodic h (sampled x r)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Transfer
