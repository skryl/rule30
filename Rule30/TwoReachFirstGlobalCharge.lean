import Rule30.TwoReachFirstGlobal

/-!
Bound the number of pins contributed by each table dimension through
a global deadline. The first r releases contain at most the same
number of clauses as the prefix pool at ordinary horizon r−1.
-/
namespace Rule30.Two.Reach.First.Global
open Barrington (rank Cycle)
open Barrington.Uniform (lift)
open Pulse.Five (Formula)
open Paths (Path Atom)
open Ray (Label)
variable {n : Nat}

private theorem rank_lift (u : Formula (Atom n)) : rank (lift u)=rank u := by
  induction u <;> simp_all [lift,rank]

private theorem rank_term {q : Label n} {w : Path n} {h : Nat} (u : w∈Pool.pool q h) :
    rank (term q w)≤(2*(n+1)+5).log2+1 := by
  have l : (checks q w).length≤2*(n+1)+5 := by
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    rw [Pool.clause_size true u]
    exact Nat.le_refl _
  have v : (checks q w).length.log2≤(2*(n+1)+5).log2 := by
    by_cases e : (checks q w).length=0
    · simp [e]
    have z := (Nat.log2_lt e).mpr (Nat.lt_of_le_of_lt l Nat.lt_log2_self)
    omega
  unfold term
  refine Nat.le_trans (trim_spec (fun _ => false) _).2.2 ?_
  rw [rank]
  exact Nat.le_trans (some_rank _ _ 0 (fun _ => Nat.le_refl _)) (by omega)

private theorem gate_bound {q : Label n} {w : Path n} {h : Nat} (u : w∈Pool.pool q h)
    (cycle : Cycle) : (clause n q w cycle).length≤gateCost n := by
  have r : rank (query n q w)≤(2*(n+1)+5).log2+1+1 := by
    rw [query]
    split
    · rw [rank,rank,rank_lift,Nat.zero_max]
      exact Nat.succ_le_succ (rank_term u)
    exact Nat.zero_le _
  have e := Nat.pow_le_pow_right (by decide : 0<(4:Nat)) r
  rw [Nat.pow_succ 4 ((2*(n+1)+5).log2+1)] at e
  have b := Barrington.cost (query n q w) cycle false
  unfold gateCost unit clause
  omega

private theorem group_bound (cycle : Cycle) (n h : Nat) (q : Label n) (ws : List (Path n))
    (u : ∀ w∈ws, w∈Pool.pool q h) :
    (Unique.choose ws (clause n q) cycle).length≤ws.length*gateCost n := by
  induction ws with
  | nil => simp [Unique.choose]
  | cons w ws ih =>
    have e := gate_bound (u w List.mem_cons_self) cycle
    have z := ih (fun i g => u i (List.mem_cons_of_mem w g))
    unfold Unique.choose at *
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

def prior (q : Label n) : Nat → List (Path n)
  | 0 => []
  | h+1 => through q h

private theorem prior_step (q : Label n) (i : Nat) :
    prior q (i+1)=prior q i++batch q i := by
  cases i <;> rfl

private theorem prior_bound (q : Label n) (i : Nat) :
    (prior q i).length≤Pool.choices n^(n+1)*(i*i) := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    rw [prior]
    refine Nat.le_trans (quadratic _ _) ?_
    unfold Pool.cap
    apply Nat.mul_le_mul_left
    have a : i+1≤(i+1)*(i+1) := Nat.le_mul_of_pos_left _ (by omega)
    rw [Nat.mul_succ (i+1) (i+1)]
    omega

def charge (d : Nat) (q : Label n) := (prior q (seen d n)).length*gateCost n

theorem charge_step_cycle (cycle : Cycle) (t n : Nat) (q : Label n) :
    charge t q+(group t n q cycle).length≤charge (t+1) q := by
  rw [charge,charge,group,batchAt,seen_step]
  split
  · rw [prior_step,List.length_append,Nat.add_mul]
    exact Nat.add_le_add_left (group_bound cycle n (seen t n) q _ fun _ e => (member e).2.1) _
  simp [Unique.choose]

theorem charge_step (t n : Nat) (q : Label n) :
    charge t q+(group t n q .a).length≤charge (t+1) q :=
  charge_step_cycle .a t n q

def ledger (d : Nat) : List (Label n) → Nat
  | [] => 0
  | q::qs => charge d q+ledger d qs

private theorem ledger_step (cycle : Cycle) (t n : Nat) (qs : List (Label n)) :
    ledger t qs+(Unique.choose qs (group t n) cycle).length≤ledger (t+1) qs := by
  induction qs with
  | nil => simp [ledger,Unique.choose]
  | cons q qs ih =>
    have u := charge_step_cycle cycle t n q
    unfold Unique.choose at *
    rw [ledger,ledger,List.flatMap_cons,List.length_append]
    omega

private theorem ledger_bound (d n : Nat) (qs : List (Label n)) :
    ledger d qs≤qs.length*(Pool.choices n^(n+1)*(seen d n*seen d n)*gateCost n) := by
  induction qs with
  | nil => simp [ledger]
  | cons q qs ih =>
    rw [ledger,List.length_cons,Nat.succ_mul,Nat.add_comm (qs.length*_)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (prior_bound q _)) ih

def bill (d n : Nat) := ledger d (Paths.labels n)

theorem bill_step_cycle (cycle : Cycle) (t n : Nat) :
    bill t n+(table t n cycle).length≤bill (t+1) n :=
  ledger_step cycle t n _

theorem bill_step (t n : Nat) : bill t n+(table t n .a).length≤bill (t+1) n :=
  bill_step_cycle .a t n

theorem bill_bound (d n : Nat) : 2^(n+1)*bill d n≤d*d := by
  have g := ledger_bound d n (Paths.labels n)
  rw [Paths.labels,List.length_ofFn] at g
  have l : bill d n≤coefficient n*(seen d n*seen d n) := by
    refine Nat.le_trans g (Nat.le_of_eq ?_)
    unfold coefficient
    ac_rfl
  have a : seen d n≤d := Nat.div_le_self _ _
  calc
    _ ≤ 2^(n+1)*((coefficient n+1)*(seen d n*seen d n)) :=
      Nat.mul_le_mul_left _ (Nat.le_trans l (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    _ = (seen d n*stride n)*seen d n := by unfold stride;ac_rfl
    _ ≤ d*d := Nat.mul_le_mul (interval d n).1 a

end Rule30.Two.Reach.First.Global
