import Rule30.Simulation

/-!
A necessary condition for a finite-state alarm. The input alphabet can
encode a single cell, a fixed window, or any other reading. None is the
absorbing alarm outcome. A live state still has a path to an alarm.

If at most n states are live, some word of length at most n(n+1)/2
leaves no live possibilities, whatever the starting state. At a stage
with k possible distinct states, a shortest route from their union
to an alarm costs at most n-k+1 more symbols. Remaining states may
also merge or lose all routes to acceptance.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Filter

variable {Q A : Type}

structure Machine (Q A : Type) where
  start : Q
  next : Q → A → Option Q

namespace Machine
variable (m : Machine Q A)

def read (m : Machine Q A) (q : Option Q) : List A → Option Q
  | [] => q
  | a::w => m.read (q.bind fun s => m.next s a) w

theorem silent (w : List A) : m.read none w = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem append (q : Option Q) (u v : List A) :
    m.read q (u++v) = m.read (m.read q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons _ _ ih => exact ih _

def Live (q : Q) := ∃ w, m.read (some q) w = none

def Open (q : Option Q) := ∃ s, q = some s ∧ m.Live s

theorem earlier {q : Option Q} {w : List A} (h : m.Open (m.read q w)) :
    m.Open q := by
  obtain ⟨r,eq,v,e⟩ := h
  cases q with
  | none => rw [silent] at eq; contradiction
  | some s => exact ⟨s,rfl,w++v,by rw [append,eq,e]⟩

/-- A first exit from a set, along any route to the alarm. -/
private theorem exit (S : List Q) {q : Q} (hq : q∈S) {w : List A}
    (e : m.read (some q) w = none) :
    ∃ r∈S, ∃ a, m.next r a = none ∨
      ∃ s, s∉S ∧ m.Live s ∧ m.next r a = some s := by
  induction w generalizing q with
  | nil => contradiction
  | cons a w ih =>
    rw [read,Option.some_bind] at e
    cases h : m.next q a with
    | none => exact ⟨q,hq,a,.inl h⟩
    | some s =>
      rw [h] at e
      by_cases hs : s∈S
      · exact ih hs e
      exact ⟨q,hq,a,.inr ⟨s,hs,⟨w,e⟩,h⟩⟩

/-- The reserve R covers all live states outside S. -/
private theorem quick (S R : List Q) (cover : ∀ q, m.Live q → q∈S ∨ q∈R)
    (someLive : ∃ q∈S, m.Live q) :
    ∃ q∈S, ∃ w, w.length ≤ R.length+1 ∧ m.read (some q) w = none := by
  classical
  suffices ∀ n, ∀ S R : List Q, R.length = n →
      (∀ q, m.Live q → q∈S ∨ q∈R) → (∃ q∈S, m.Live q) →
      ∃ q∈S, ∃ w, w.length ≤ R.length+1 ∧ m.read (some q) w = none from
    this _ S R rfl cover someLive
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro S R rfl cov ⟨q,hq,w,e⟩
    obtain ⟨r,hr,a,h|⟨s,hout,live,f⟩⟩ := m.exit S hq e
    · exact ⟨r,hr,[a],by simp,by simpa [read] using h⟩
    have hs := (cov s live).resolve_left hout
    have pos : 0<R.length := List.length_pos_of_mem hs
    have len := List.length_erase_of_mem hs
    have cov' : ∀ x, m.Live x → x∈s::S ∨ x∈R.erase s := by
      intro x hx
      by_cases d : x=s
      · exact .inl (by simp [d])
      rw [List.mem_erase_of_ne d,List.mem_cons]
      exact (cov x hx).imp_left Or.inr
    obtain ⟨x,hx,v,hv,g⟩ := ih _ (by rw [len]; omega) _ _ rfl cov' ⟨s,by simp,live⟩
    rcases List.mem_cons.mp hx with rfl|hS
    · exact ⟨r,hr,a::v,by simp;omega,by rw [read,Option.some_bind,f,g]⟩
    exact ⟨x,hS,v,by omega,g⟩

/-- Extract the distinct members of a list from a covering list.
Every newly extracted member consumes one element of the reserve. -/
private theorem split (L X : List Q) (incl : ∀ q∈X, q∈L) :
    ∃ S R : List Q, (∀ q, q∈S ↔ q∈X) ∧ S.length ≤ X.length ∧
      S.length+R.length=L.length ∧ (∀ q∈L, q∈S ∨ q∈R) := by
  classical
  induction X with
  | nil => exact ⟨[],L,by simp⟩
  | cons x X ih =>
    obtain ⟨S,R,h,le,len,cov⟩ := ih (fun q hq => incl q (List.mem_cons_of_mem x hq))
    by_cases hx : x∈S
    · refine ⟨S,R,?_,by simp; omega,len,cov⟩
      intro q
      rw [List.mem_cons,←h]
      exact ⟨Or.inr,by rintro (rfl|e) <;> assumption⟩
    have hr := (cov x (incl x (by simp))).resolve_left hx
    have pos := List.length_pos_of_mem hr
    refine ⟨x::S,R.erase x,by simp [h],by simp [le],
      by simp [List.length_erase_of_mem hr];omega,?_⟩
    intro q hq
    by_cases d : q=x
    · exact .inl (by simp [d])
    rw [List.mem_erase_of_ne d,List.mem_cons]
    exact (cov q hq).imp_left Or.inr

def budget (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => budget n k + (n-k)

theorem cost (n : Nat) : budget n n = n*(n+1)/2 := by
  have e (k : Nat) (hk : k≤n) : 2*budget n k + k*k = 2*n*k + k := by
    induction k with
    | zero => simp [budget]
    | succ k ih =>
      have := ih (by omega)
      rw [budget,Nat.mul_succ (k+1) k,Nat.succ_mul k k,Nat.mul_succ (2*n) k]
      omega
  have h := e n (Nat.le_refl _)
  rw [Nat.mul_assoc] at h
  rw [Nat.mul_succ]
  omega

/-- The bound uses the number of live states, even if the rejecting
region is much larger or infinite. -/
theorem compress (L : List Q) (all : ∀ q, m.Live q → q∈L)
    (k : Nat) (X : List Q) (size : X.length≤k) (good : ∀ q∈X, m.Live q) :
    ∃ w : List A, w.length ≤ budget L.length k ∧ ∀ q∈X, ¬m.Open (m.read (some q) w) := by
  classical
  induction k generalizing X with
  | zero =>
    have h : X=[] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[],by simp [h,budget]⟩
  | succ k ih =>
    obtain ⟨S,R,hS,le,len,cov⟩ := split L X (fun q hq => all _ (good _ hq))
    have active : ∀ q∈S, m.Live q := fun q hq => good _ ((hS q).mp hq)
    by_cases short : S.length≤k
    · obtain ⟨w,hw,e⟩ := ih S short active
      exact ⟨w,by rw [budget];omega,fun q hq => e q ((hS q).mpr hq)⟩
    have pos : ∃ q∈S, m.Live q := by
      obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil S (show S≠[] by intro e; simp [e] at short)
      exact ⟨q,hq,active q hq⟩
    obtain ⟨q,hq,u,hu,e⟩ := m.quick S R (fun r z => cov r (all _ z)) pos
    let f (s : Q) := m.read (some s) u
    let Y := ((S.erase q).filterMap f).filter (fun s => decide (m.Live s))
    have small : Y.length ≤ k := by
      have a := List.length_filter_le (fun s => decide (m.Live s)) ((S.erase q).filterMap f)
      have b := List.length_filterMap_le f (S.erase q)
      have c := List.length_erase_of_mem hq
      unfold Y
      omega
    obtain ⟨v,hv,clear⟩ := ih Y small (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    refine ⟨u++v,by rw [List.length_append,budget];omega,?_⟩
    intro s hs lift
    rw [append] at lift
    obtain ⟨r,eq,live⟩ := m.earlier lift
    have d : s≠q := by rintro rfl;rw [e] at eq;contradiction
    have hr : r∈Y := List.mem_filter.mpr ⟨List.mem_filterMap.mpr
      ⟨s,(List.mem_erase_of_ne d).mpr ((hS s).mpr hs),eq⟩,decide_eq_true live⟩
    rw [eq] at lift
    exact clear r hr lift

theorem resolving (L : List Q) (all : ∀ q, m.Live q → q∈L) :
    ∃ w : List A, w.length ≤ L.length*(L.length+1)/2 ∧
      ∀ s, ¬ m.Open (m.read s w) := by
  classical
  let X := L.filter (fun s => decide (m.Live s))
  obtain ⟨w,hw,h⟩ := m.compress L all L.length X (List.length_filter_le ..)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  refine ⟨w,by rwa [cost] at hw,?_⟩
  intro s e
  obtain ⟨q,rfl,a⟩ := m.earlier e
  exact h q (List.mem_filter.mpr ⟨all q a,decide_eq_true a⟩) e

/-- From one known live state a shortest alarm path has length at
most the number of live states. -/
theorem shortest (L : List Q) (all : ∀ q, m.Live q → q∈L) {q : Q} (h : m.Live q) :
    ∃ v : List A, v.length ≤ L.length ∧ m.read (some q) v = none := by
  classical
  have cov (r : Q) (a : m.Live r) : r∈[q] ∨ r∈L.erase q := by
    by_cases e : r=q
    · exact .inl (by simp [e])
    exact .inr ((List.mem_erase_of_ne e).mpr (all _ a))
  obtain ⟨r,hr,v,hv,e⟩ := m.quick [q] (L.erase q) cov ⟨q,by simp,h⟩
  have := List.length_pos_of_mem (all q h)
  rw [List.length_erase_of_mem (all q h)] at hv
  rw [List.mem_singleton.mp hr] at e
  exact ⟨v,by omega,e⟩

end Machine
end Rule30.Rotor.Front.Pair.Compass.Queue.Filter
