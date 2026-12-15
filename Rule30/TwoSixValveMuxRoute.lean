import Rule30.TwoSixValveMuxLine

/-!
A request on a substep is independent of every sample on that
substep or later. Broadcast two dedicated signals and route the
unique requested extra signal on each substep. This reproduces
the line result at every tick, including before the first hit.
-/
namespace Rule30.Two.Six.Valve.Mux
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)

def Earlier (k j t i : Nat) := k<t ∨ (k=t ∧ side j<side i)

def wanted (x : Channels) (r start : Tape) (i t d : Nat) : Tape :=
  fun j => decide (2≤j ∧ j<i ∧ side j=d) && requests x r start j t

def pick (x : Channels) (r start : Tape) (i t d : Nat) :=
  Odometer.first (wanted x r start i t d) i

def reduced (x : Channels) (r start : Tape) (i : Nat) : Channels :=
  fun t j => if j<2 then x t j else
    let p := pick x r start i t (side j)
    if p=j then x t p else false

variable {s : Board} {x y : Channels} {r start : Tape} {i j t b a : Nat}

theorem cause (e : ∀ k j, j<i → Earlier k j t i → x k j=y k j) :
    requests x r start i t=requests y r start i t := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    rw [requests,requests]
    by_cases u : hold i≤t
    · have f : Earlier (t-hold i) i t (i+1) := by
        by_cases q : hold i=0
        · obtain ⟨c,d⟩ := paired i q
          exact Or.inr ⟨by omega,by omega⟩
        exact Or.inl (by omega)
      have g : requests x r start i (t-hold i)=requests y r start i (t-hold i) := by
        apply ih
        intro k j l h
        exact e k j (by omega) (by unfold Earlier at *;omega)
      simp only [if_pos u,g,e _ _ (by omega) f]
    simp only [if_neg u]

theorem causal_pick (e : ∀ k j, j<i → k<t ∨ (k=t ∧ side j<a) → x k j=y k j) :
    pick x r start i t a=pick y r start i t a := by
  unfold pick
  congr 1
  funext j
  by_cases l : 2≤j ∧ j<i ∧ side j=a
  · have g : requests x r start j t=requests y r start j t := by
      apply cause
      intro k d m f
      exact e k d (by omega) (by unfold Earlier at *;omega)
    rw [wanted,wanted,g]
  simp only [wanted,decide_eq_false l,Bool.false_and]

theorem route (h : Calibrated s) (g : Locked s r i a) (z : a≤b) (l : j<i)
    (f : requests (physical s b) r start j t=true) :
    reduced (physical s b) r start i t j=physical s b t j := by
  by_cases u : j<2
  · exact if_pos u
  let p := pick (physical s b) r start i t (side j)
  have e : wanted (physical s b) r start i t (side j) j=true := by
    rw [wanted,decide_eq_true (by omega),f];rfl
  obtain ⟨m,c,y⟩ := Odometer.first_spec (wanted (physical s b) r start i t (side j)) i
  have v : wanted (physical s b) r start i t (side j) p=true := by
    by_cases d : j<p
    · exact False.elim (Bool.noConfusion (e.symm.trans (c _ d)))
    cases x : wanted (physical s b) r start i t (side j) p with
    | true => rfl
    | false =>
      have r' : p=i := y x
      omega
  simp only [wanted,Bool.and_eq_true,decide_eq_true_eq] at v
  have k : p=j := one h g z v.1.1 (by omega) (by omega) (by omega) v.1.2.2 v.2 f
  rw [reduced,if_neg u]
  change (if p=j then physical s b t p else false)=_
  rw [k,if_pos rfl]

theorem same (h : Calibrated s) (g : Locked s r i a) (z : a≤b) (l : j≤i) :
    requests (reduced (physical s b) r start i) r start j t=
      requests (physical s b) r start j t := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    simp only [requests,ih (by omega)]
    split
    · split
      next e => rw [route h g z (by omega) e]
      rfl
    rfl

theorem identical (h : Calibrated s) (g : Locked s r i a) (z : a≤b)
    (start : Tape) (t : Nat) :
    emit (reduced (physical s b) r start i) r start i t=
      emit (physical s b) r start i t := by
  simp only [emit,same h g z (Nat.le_refl i)]

end Rule30.Two.Six.Valve.Mux
