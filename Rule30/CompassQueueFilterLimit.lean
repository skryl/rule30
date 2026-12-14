import Rule30.CompassQueueFilterMark

/-!
A single forbidden word on entire limiting trajectories for each
putative finite-state receiver. These are mathematical limit rows.
Every finite observation used in the argument has matching ordinary
finite Queue inputs with opposite answers.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Filter
open Plan (Target)
open CTS (Program)
open Pulse (Word)

def first (s : Nat → Bool) : Nat → Word
  | 0 => []
  | n+1 => first s n ++ [s n]

theorem length_first (s : Nat → Bool) (n : Nat) : (first s n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [first,ih]

theorem earlier (s : Nat → Bool) {n k : Nat} (le : k≤n) :
    ∃ v, first s n=first s k++v := by
  induction n with
  | zero => exact ⟨[],by rw [show k=0 by omega,List.append_nil]⟩
  | succ n ih =>
    by_cases eq : k=n+1
    · exact ⟨[],by rw [eq,List.append_nil]⟩
    obtain ⟨v,e⟩ := ih (by omega)
    exact ⟨v++[s n],by rw [first,e,List.append_assoc]⟩

def Quiet (p : Target) (s : Nat → Bool) := ∀ k, ¬Mark p (first s k)

theorem blank (p : Target) : Quiet p (fun _ => false) := by
  intro k
  have zeros : first (fun _ => false) k=List.replicate k false := by
    induction k with
    | zero => rfl
    | succ k ih => rw [first,ih,List.replicate_succ']
  rw [zeros]
  exact zero_quiet p k

theorem tap_bound (p : Program) (j : Nat) : (panel p).tap j ≤ -↑j-3 := by
  induction j with
  | zero =>
    have h := (panel p).geometry 0
    have e : (panel p).source = -2 := rfl
    omega
  | succ j ih =>
    have : (panel p).tap (j+1) < (panel p).tap j := (panel p).decreasing (by omega)
    omega

theorem untouched (p : Program) (w v : Word) (i : Int)
    (h : (panel p).tap (3*w.length+1) < i) :
    (code p).row (w++v) i=(code p).row w i := by
  have d : launch 0 (w++v)=launch 0 w+2^(3*w.length+1)*(body v/2) := by
    rw [added,limit,Nat.zero_add,Nat.add_comm _ (launch 0 w),Nat.pow_succ,Nat.mul_assoc,twice]
  rw [encoded,encoded,install,install,Panel.deck,Panel.deck,d]
  exact (panel p).periodic _ _ _ _ h

/-- The bit at any specified site stabilizes after finitely many
symbols. The resulting row need not have finite support on the left. -/
def limitRow (p : Program) (s : Nat → Bool) : Row :=
  fun i => (code p).row (first s (-i).toNat) i

theorem stable (p : Program) (s : Nat → Bool) (n : Nat) (i : Int) (hn : -↑n≤i) :
    (code p).row (first s n) i = limitRow p s i := by
  obtain ⟨v,e⟩ := earlier s (show (-i).toNat ≤ n by omega)
  rw [limitRow,e]
  apply untouched
  rw [length_first]
  have := tap_bound p (3*(-i).toNat+1)
  omega

variable {A Q : Type}

def trace (p : Program) (i : Int) (probe : (Nat → Bool) → A) (s : Nat → Bool) (t : Nat) :=
  probe (fun j => run (limitRow p s) t (i+j))

theorem pending_limit (p : Target) (i : Int) (probe : (Nat → Bool) → A)
    {s : Nat → Bool} (h : Quiet p s) (n : Nat) :
    Pending (Mark p) (feed p.prog i probe) (trace p.prog i probe s) n := by
  let k := n+(-i).toNat
  have enough : n≤date p.prog i (first s k).length := by
    rw [date,length_first]
    have := tap_bound p.prog (3*k+2)
    unfold k at *
    omega
  have same (r : Nat) (hr : r<n) : feed p.prog i probe (first s k) r =
      trace p.prog i probe s r := by
    apply congrArg probe
    funext j
    apply light_cone
    intro x lo _
    exact stable _ _ _ _ (by unfold k; omega)
  obtain ⟨⟨w,a,u⟩,⟨v,b,z⟩⟩ := pending_mark p i probe _ (h k) enough
  exact ⟨⟨w,a,fun r hr => (u r hr).trans (same r hr)⟩,
    ⟨v,b,fun r hr => (z r hr).trans (same r hr)⟩⟩

/-- A necessary condition on a fixed cyclic program, with no
assumption about the complexity or length of its appendants. -/
theorem common_gap {m : Machine Q A} {p : Target} {i : Int} {probe : (Nat → Bool) → A}
    (e : m.Exact (Mark p) (feed p.prog i probe))
    (L : List Q) (all : ∀ q, m.Live q → q∈L) :
    ∃ v : List A, v.length ≤ L.length*(L.length+1)/2 ∧
      ∀ s, Quiet p s → ∀ t, slice (trace p.prog i probe s) t v.length ≠ v := by
  obtain ⟨v,len,a⟩ := Machine.missing e L all
  exact ⟨v,len,fun _ h _ => a _ _ (pending_limit p i probe h _)⟩

/-- At a common observed prefix of arbitrary length a shorter word
must be missing among the immediate continuations. -/
theorem local_gap {m : Machine Q A} {p : Target} {i : Int} {probe : (Nat → Bool) → A}
    (e : m.Exact (Mark p) (feed p.prog i probe))
    (L : List Q) (all : ∀ q, m.Live q → q∈L) (a : Nat → A) (u : Nat) :
    ∃ v : List A, v.length ≤ L.length ∧
      ∀ s, Quiet p s → (∀ r<u, trace p.prog i probe s r = a r) →
        slice (trace p.prog i probe s) u v.length ≠ v := by
  obtain ⟨v,len,z⟩ := Machine.missing_after e L all a u
  exact ⟨v,len,fun _ h => z _ (pending_limit p i probe h _)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Filter
