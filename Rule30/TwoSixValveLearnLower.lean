import Rule30.TwoSixValveLearnPort

/-!
A sharp state lower bound for deterministic clocks with arbitrary
restart times on one fixed physical trajectory. Even a device
given the absolute tick and the whole physical row has the same
future after two histories meet at a common tick.
-/
namespace Rule30.Two.Six.Valve.Learn.Lower
open Arithmetic (Tape)

/-- At absolute time t the update may inspect arbitrary data of
the fixed ambient trajectory. Only the state can carry information
about the private restart. -/
structure Device (σ : Type) where
  start : Nat → σ
  step : Nat → σ → σ × Bool

variable {σ : Type}

def Device.run (d : Device σ) (a : Nat) : Nat → σ × Bool
  | 0 => (d.start a,true)
  | k+1 => d.step (a+k+1) (d.run a k).1

/-- Only the first return is required, at restarts from B onward. -/
def Exact (d : Device σ) (P B : Nat) :=
  ∀ a, B≤a → ∀ k, 0<k → k≤P → ((d.run a k).2=true ↔ k=P)

/-- Start i ticks after B. All these states occur at time B+P−1. -/
def snap (d : Device σ) (P B i : Nat) := (d.run (B+i) (P-1-i)).1

variable {d : Device σ} {P B i j a b m n : Nat}

theorem identical (t : a+i=b+j) (e : (d.run a i).1=(d.run b j).1) (k : Nat) :
    d.run a (i+k+1)=d.run b (j+k+1) := by
  induction k with
  | zero => rw [Nat.add_zero,Nat.add_zero,Device.run,Device.run,t,e]
  | succ k ih =>
    rw [Device.run,Device.run,show a+(i+k.succ)+1=b+(j+k.succ)+1 by omega]
    exact congrArg (fun s => d.step (b+(j+k.succ)+1) (Prod.fst s)) ih

theorem separate (h : Exact d P B) (l : i<j) (e : j<P) :
    snap d P B i≠snap d P B j := by
  intro same
  unfold snap at same
  have x := identical (by omega) same i
  have v := (h (B+i) (by omega) (P-1-i+i+1) (by omega) (by omega)).mpr (by omega)
  rw [x] at v
  have := (h (B+j) (by omega) (P-1-j+i+1) (by omega) (by omega)).mp v
  omega

theorem distinct (h : Exact d P B) (l : i<P) (e : j<P)
    (same : snap d P B i=snap d P B j) : i=j := by
  rcases Nat.lt_trichotomy i j with t|t|t
  · exact False.elim (separate h t e same)
  · exact t
  exact False.elim (separate h t l same.symm)

/-- P pairwise distinct reachable states, even at a single time. -/
theorem minimum (h : Exact d P B) (code : σ → Fin n)
    (g : ∀ i j, i<P → j<P → code (snap d P B i)=code (snap d P B j) →
      snap d P B i=snap d P B j) : P≤n := by
  let matchAt := fun (q : Fin n) (k : Nat) => decide (code (snap d P B k)=q)
  let ids := List.ofFn fun q : Fin n => Odometer.first (matchAt q) P
  have fits : P≤ids.length := by
    apply Mux.cover_size
    intro i l
    let q := code (snap d P B i)
    let k := Odometer.first (matchAt q) P
    obtain ⟨_,f,y⟩ := Odometer.first_spec (matchAt q) P
    have e : matchAt q i=true := decide_eq_true rfl
    have v : k≤i := by
      by_cases a : i<k
      · exact False.elim (Bool.noConfusion (e.symm.trans (f i a)))
      omega
    have u : matchAt q k=true := by
      cases a : matchAt q k with
      | true => rfl
      | false => have : k=P := y a;omega
    have t : k=i := distinct h (by omega) l (g k i (by omega) l (of_decide_eq_true u))
    exact List.mem_ofFn.mpr ⟨q,t⟩
  simpa only [ids,List.length_ofFn] using fits

theorem bits (h : Exact d (2^m) B) (code : σ → Fin (2^n))
    (g : ∀ i j, i<2^m → j<2^m → code (snap d (2^m) B i)=code (snap d (2^m) B j) →
      snap d (2^m) B i=snap d (2^m) B j) : m≤n := by
  have y := minimum h code g
  by_cases l : n<m
  · exact False.elim (Nat.not_lt_of_ge y (Nat.pow_lt_pow_of_lt (by decide) l))
  omega

end Rule30.Two.Six.Valve.Learn.Lower
