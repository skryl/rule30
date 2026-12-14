import Rule30.Crossing.SecondRoute

namespace Rule30.PhaseReader.Memory.Route.Waves
open Switch (Pair)

def span (k : Nat) := 6+80*(k+1)
def gap (k : Nat) := 2^(span k)
def slot : Nat → Nat
  | 0 => 0
  | n+1 => slot n + gap (slot n)

def padding (i : Nat) := List.replicate (gap (slot i)-1) ((false,true) : Pair)
def expand (i : Nat) : List Pair → List Pair
  | [] => []
  | p::ps => p :: (padding i ++ expand (i+1) ps)

theorem send_append (v : Pair) (as bs : List Pair) :
    send v (as++bs) = send (send v as) bs := by
  induction as generalizing v with
  | nil => rfl
  | cons p as ih => exact ih _

theorem cycle {s : Pair} (h : Live s) :
    next (next (next s (false,true)) (false,true)) (false,true) = s := by
  obtain ⟨u,v⟩ := s
  unfold Live at h
  revert h
  cases u <;> cases v <;> decide

private theorem three (j : Nat) : ∃ k, 2^(2*j)=3*k+1 := by
  induction j with
  | zero => exact ⟨0,rfl⟩
  | succ j ih =>
    obtain ⟨k,e⟩ := ih
    refine ⟨4*k+1,?_⟩
    rw [Nat.mul_succ,Nat.pow_add,e]
    omega

private theorem repeated {s : Pair} (h : Live s) (m : Nat) :
    send s (List.replicate (3*m) ((false,true) : Pair)) = s := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,List.replicate_succ,List.replicate_succ,List.replicate_succ,
      send,send,send,cycle h,ih]

theorem filled {s : Pair} (h : Live s) (i : Nat) : send s (padding i) = s := by
  obtain ⟨k,e⟩ := three (3+40*(slot i+1))
  rw [padding,gap,span,show 6+80*(slot i+1)=2*(3+40*(slot i+1)) by omega,e,
    Nat.add_sub_cancel,repeated h]

theorem expanded (v : Pair) (i : Nat) (ps : List Pair) :
    send v (expand i ps) = send v ps := by
  induction ps generalizing i v with
  | nil => rfl
  | cons p ps ih => rw [expand,send,send,send_append,filled (live _ _),ih]

theorem expanded_length (i : Nat) (ps : List Pair) :
    slot i+(expand i ps).length = slot (i+ps.length) := by
  induction ps generalizing i with
  | nil => simp [expand]
  | cons p ps ih =>
    have q := ih (i+1)
    have lt : 0 < gap (slot i) := Nat.pow_pos (by decide)
    rw [slot] at q
    rw [expand,List.length_cons,List.length_append,padding,List.length_replicate,
      List.length_cons,show i+(ps.length+1)=i+1+ps.length by omega]
    omega

theorem expanded_append (i : Nat) (as bs : List Pair) :
    expand i (as++bs) = expand i as ++ expand (i+as.length) bs := by
  induction as generalizing i with
  | nil => simp [expand]
  | cons p as ih =>
    rw [List.cons_append,expand,expand,ih,List.cons_append,List.append_assoc,List.length_cons,
      show i+(as.length+1) = i+1+as.length by omega]

theorem monotone {i j : Nat} (le : i ≤ j) : slot i ≤ slot j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [slot];omega

theorem divides {i j : Nat} (le : i ≤ j) :
    gap (slot i) ∣ 50*(slot j-slot i) := by
  induction le with
  | refl => simp
  | @step n le ih =>
    have lt := monotone le
    have d : gap (slot i) ∣ gap (slot n) := Nat.pow_dvd_pow 2 (by unfold span;omega)
    rw [slot,show slot n+gap (slot n)-slot i=slot n-slot i+gap (slot n) by omega,
      Nat.mul_add]
    exact Nat.dvd_add ih (Nat.dvd_trans d (Nat.dvd_mul_left _ _))

def ray (i : Nat) : Int := -80*slot i-34
def sweep (n : Nat) := 50*slot n
def board (v : Pair) (ps : List Pair) := seed v (expand 0 ps)
def view (x : Row) (n i t : Nat) := atSite (front x (sweep n+t)) (ray i)

theorem apart {i j : Nat} (lt : i < j) : ray j+19 < ray i-46 := by
  have h := monotone lt
  have pos : 0 < gap (slot i) := Nat.pow_pos (by decide)
  rw [slot] at h
  unfold ray;omega

theorem timing (x : Row) (blank : ∀ j : Int, 5 < j → x j = false)
    {i n : Nat} (le : i ≤ n) (t : Nat) (j : Int) (lo : -46 ≤ j) :
    view x n i t j = view x i i t j := by
  obtain ⟨k,h⟩ := divides le
  have lt := monotone le
  have once (r : Nat) : front x (r+gap (slot i)) (ray i+j) = front x r (ray i+j) := by
    have eq (u : Nat) : Cascade.frame x 5 u (5-(ray i+j)) = front x u (ray i+j) := by
      rw [Cascade.frame,front];congr 1;omega
    rw [←eq,←eq]
    exact Cascade.prefix_period x 5 blank (span (slot i)) r (5-(ray i+j))
      (by unfold span ray;omega)
  have r (m : Nat) : front x (sweep i+t+gap (slot i)*m) (ray i+j) =
      front x (sweep i+t) (ray i+j) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,once,ih]
  have p := r k
  rw [←h,show sweep i+t+50*(slot n-slot i) = sweep n+t by unfold sweep;omega] at p
  exact p

theorem at_round (x : Row) (i t : Nat) :
    view x i i t = dest (stage x (slot i)) t := by
  rw [view,dest,stage,Connect.local_eq,←combine]
  funext j
  rw [atSite,atSite,atSite,sweep]
  congr 1;unfold ray;omega

theorem advance (x : Row) (n i t u : Nat) :
    front (view x n i t) u = view x n i (t+u) := by
  rw [view,view,Connect.local_eq,←combine,Nat.add_assoc]

theorem prepared (v : Pair) (as : List Pair) (p : Pair) (ps : List Pair) :
    let x := board v (as++p::ps)
    let k := slot as.length
    Ready (stage x k) (send v as) (p::(padding as.length ++ expand (as.length+1) ps)) := by
  have h := reached v (expand 0 as) (expand (0+as.length) (p::ps))
  have len : (expand 0 as).length=slot as.length := by
    have z := expanded_length 0 as
    simpa [slot] using z
  rw [←expanded_append,Nat.zero_add] at h
  rw [len,expanded] at h
  exact h

end Rule30.PhaseReader.Memory.Route.Waves
