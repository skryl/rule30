import Rule30.ForwardQueueTrial

/-!
The bounded observer uses only the two scheduled samples for each
address through the proposed step. Neither intervening columns nor
future samples are arguments. The table of signs still grows with
the observation budget.
-/
namespace Rule30.ForwardQueue
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program initial next)

def PairAt (r : Wiring) (s : Sensor) (i : Nat) :=
  (s (r.tick (3*i+1)),s (r.tick (3*i+2)))

def Evidence (r : Wiring) (s t : Sensor) (n : Nat) :=
  ∀ i, i≤n → PairAt r s i=PairAt r t i

variable {r : Wiring} {s t : Sensor} {n i : Nat}

theorem Evidence.peek (h : Evidence r s t n) (a : i≤n) (e : Nat) :
    r.peek s e (3*i) = r.peek t e (3*i) := by
  obtain ⟨u,v⟩ := Prod.mk.inj (h i a)
  simp only [Wiring.peek,Wiring.bit,u,v]

theorem Evidence.scan (h : Evidence r s t n) (k i e : Nat) (a : i+k≤n) :
    r.scan s k e (3*i)=r.scan t k e (3*i) := by
  induction k generalizing i e with
  | zero => rw [Wiring.scan,Wiring.scan,h.peek (by omega : i≤n)]
  | succ k ih =>
    rw [Wiring.scan,Wiring.scan,h.peek (by omega : i≤n),←Nat.mul_succ]
    split
    · rfl
    exact ih _ _ (by omega)

theorem Evidence.walk (h : Evidence r s t n) (m : Option Nat)
    (k i : Nat) (a : i+k≤n) (c : Clock) (b : c.head=3*i) :
    r.walk s m k c=r.walk t m k c := by
  induction k generalizing i c with
  | zero =>
    have u : c.read r s=c.read r t := by rw [Clock.read,Clock.read,b,h.peek (by omega : i≤n)]
    cases m <;> simp only [Wiring.walk,Clock.report,u]
  | succ k ih =>
    have u : c.read r s=c.read r t := by rw [Clock.read,Clock.read,b,h.peek (by omega : i≤n)]
    have v : c.report r s m=c.report r t m := by cases m <;> simp only [Clock.report,u]
    rw [Wiring.walk,Wiring.walk,v,Clock.next,Clock.next,u]
    cases c.read r t with
    | none => rw [ih i (by omega) _ b]
    | some x =>
      have f : (c.move r x).head=3*(i+1) := by
        change c.head+3=_
        omega
      rw [ih (i+1) (by omega) _ f]

theorem Evidence.trial (h : Evidence r s t n) (m : Option Nat) :
    r.trial s m n=r.trial t m n := by
  have g : Evidence r.plain s t n := h
  have e : r.scan s n 0 0 = r.scan t n 0 0 := h.scan n 0 0 (by omega)
  rw [Wiring.trial,Wiring.trial,e]
  cases r.scan t n 0 0 with
  | none => exact g.walk m n 0 (by omega) (start 0) rfl
  | some k => exact h.walk m n 0 (by omega) (start k) rfl

def deadline (r : Wiring) (n : Nat) := r.tick (3*n+2)

/-- A causal Boolean observation at the actual tick. -/
def Wiring.listen (r : Wiring) (s : Sensor) (m : Option Nat) (t : Nat) :=
  (List.range (t+1)).any fun n => decide (deadline r n=t) && r.trial s m n

variable {p : Program} {site : Int}

theorem ascending (h : live p site) (a : i<n) :
    deadline (wire p site) i<deadline (wire p site) n :=
  chronological h _ _ (by omega)

theorem lower (h : live p site) (n : Nat) : n≤deadline (wire p site) n := by
  induction n with
  | zero => omega
  | succ n ih => have := ascending h (by omega : n<n+1);omega

theorem evidence (h : live p site)
    (a : ∀ k≤deadline (wire p site) n, s k=t k) :
    Evidence (wire p site) s t n := by
  intro i g
  have v := chronological h (3*i+1) (3*n+2) (by omega)
  have u : (wire p site).tick (3*i+2) ≤ (wire p site).tick (3*n+2) := by
    by_cases m : i=n
    · rw [m];exact Nat.le_refl _
    exact Nat.le_of_lt (chronological h _ _ (by omega))
  rw [PairAt,PairAt,a _ (Nat.le_of_lt v),a _ u]

theorem heard (h : live p site) (s : Sensor) (m : Option Nat) (n : Nat) :
    (wire p site).listen s m (deadline (wire p site) n)=
      (wire p site).trial s m n := by
  apply Bool.eq_iff_iff.mpr
  simp only [Wiring.listen,List.any_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j,_,a,v⟩
    have e : j=n := by
      by_cases w : j=n
      · exact w
      rcases (show j<n ∨ n<j by omega) with g|g
      · have := ascending h g;omega
      · have := ascending h g;omega
    rwa [←e]
  intro v
  exact ⟨n,Nat.lt_succ_of_le (lower h n),rfl,v⟩

theorem causal (h : live p site) (m : Option Nat) (u : Nat)
    (a : ∀ k≤u, s k=t k) :
    (wire p site).listen s m u=(wire p site).listen t m u := by
  by_cases e : ∃ n, deadline (wire p site) n=u
  · obtain ⟨n,rfl⟩ := e
    rw [heard h,heard h,(evidence h a).trial]
  have f : ∀ n, deadline (wire p site) n≠u := fun n z => e ⟨n,z⟩
  simp [Wiring.listen,f]

theorem observed (h : live p site) (w : Word) (m : Option Nat) :
    Halts next (goal m) (initial p w) ↔
      ∃ t, (wire p site).listen (capture p site w) m t=true := by
  constructor
  · rintro ⟨n,v⟩
    refine ⟨deadline (wire p site) n,?_⟩
    rw [heard h,trial h]
    exact ⟨n,Nat.le_refl _,v⟩
  rintro ⟨t,v⟩
  simp only [Wiring.listen,List.any_eq_true,Bool.and_eq_true,trial h] at v
  obtain ⟨_,_,_,k,_,u⟩ := v
  exact ⟨k,u⟩

end Rule30.ForwardQueue
