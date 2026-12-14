import Rule30.DiamondReturn

/-!
Leave enough idle instructions between successive active pairs to
align all reads and writes in a finite prefix. The carrier is handed
through the intervening packets by the same physical computation.
-/
namespace Rule30.Diamond

def slot : Nat → Nat
  | 0 => 0
  | i+1 => slot i+span (slot i)

variable {i j n k : Nat}

theorem growing (h : i<j) : slot i<slot j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have p : 0<span (slot j) := Nat.two_pow_pos _
    rw [slot]
    by_cases e : i=j
    · rw [e];omega
    have := ih (by omega)
    omega

theorem monotone (h : i≤j) : slot i≤slot j := by
  by_cases e : i=j
  · rw [e];exact Nat.le_refl _
  exact Nat.le_of_lt (growing (by omega))

theorem lower (i : Nat) : i≤slot i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have step : slot i<slot (Nat.succ i) := growing (Nat.lt_succ_self i)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih step)

theorem unique_slot (e : slot i=slot j) : i=j := by
  by_cases h : i<j
  · have := growing h;omega
  by_cases h : j<i
  · have := growing h;omega
  omega

private def scan (p : Program) (j : Nat) : Nat → Data
  | 0 => if slot 0=j then p 0 else idle
  | i+1 => if slot (i+1)=j then p (i+1) else scan p j i

def sparse (p : Program) (j : Nat) := scan p j j

theorem found (p : Program) (i : Nat) : sparse p (slot i)=p i := by
  have e (n : Nat) (h : i≤n) : scan p (slot i) n=p i := by
    induction n with
    | zero => rw [show i=0 by omega,scan,if_pos rfl]
    | succ n ih =>
      by_cases eq : i=n+1
      · rw [eq,scan,if_pos rfl]
      rw [scan,if_neg (Nat.ne_of_gt (growing (show i<n+1 by omega)))]
      exact ih (by omega)
  exact e _ (lower i)

theorem filler (p : Program) (h : ∀ l,slot l=j → p l=idle) : sparse p j=idle := by
  have e (m : Nat) : scan p j m=idle := by
    induction m with
    | zero => rw [scan];split <;> first | rfl | apply h;assumption
    | succ m ih =>
      rw [scan]
      split
      · apply h;assumption
      exact ih
  exact e j

theorem gap (p : Program) (h : slot i<j) (u : j<slot (i+1)) :
    sparse p j=idle := by
  apply filler
  intro l hl
  by_cases b : l≤i
  · have := monotone b;omega
  have := monotone (show i+1≤l by omega)
  omega

theorem encoded (p : Program) (c : Bool) (i : Nat) :
    eval (sparse p) c (slot i)=eval p c i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e (j : Nat) (l : slot i<j) (u : j≤slot (i+1)) :
        eval (sparse p) c j=eval p c (i+1) := by
      induction j with
      | zero => omega
      | succ j prev =>
        by_cases eq : j=slot i
        · rw [eq,eval,found,ih,eval]
        rw [eval,gap p (show slot i<j by omega) (by omega),prev (by omega) (by omega)]
        cases eval p c (i+1) <;> rfl
    exact e _ (growing (Nat.lt_succ_self i)) (Nat.le_refl _)

theorem support (p : Program) (h : ∀ k≥n,p k=idle) (c : Bool) (a : Int)
    (lt : a<ray (slot n)) : seed (sparse p) c a=left a := by
  obtain ⟨j,i,hi,e⟩ := locate a (by unfold ray at lt;omega)
  have le : slot n≤j := by unfold ray at *;omega
  have z : sparse p j=idle := by
    apply filler
    intro l hl
    apply h
    by_cases u : l<n
    · have := growing u;omega
    omega
  rw [left,show (a%436).toNat=i by unfold ray at e;omega,e,cells _ _ _ _ hi,
      z,(literal c idle i).2]

theorem align (h : i≤n) : span (slot i) ∣ clock (slot n)-clock (slot i) := by
  induction n with
  | zero => rw [show i=0 by omega];simp
  | succ n ih =>
    by_cases eq : i=n+1
    · rw [eq];simp
    have le : i≤n := by omega
    have u := monotone le
    have d : span (slot i) ∣ span (slot n) :=
      Nat.pow_dvd_pow 2 (by omega : 512+436*slot i≤512+436*slot n)
    have e : clock (slot (n+1))=clock (slot n)+288*span (slot n) := by
      unfold clock;rw [slot];omega
    rw [show clock (slot (n+1))-clock (slot i) =
      clock (slot n)-clock (slot i)+288*span (slot n) by
        rw [e];unfold clock;omega]
    exact Nat.dvd_add (ih le) (Nat.dvd_mul_left_of_dvd d _)

def date (n m : Nat) := clock (slot n)+span (slot n)*m

theorem timed (p : Program) (c : Bool) (m : Nat) (h : i≤n) :
    Step (seed p c) (date n m) (ray (slot i)) (eval p c (slot i)) (p (slot i)) := by
  have u := monotone h
  have d : span (slot i) ∣ span (slot n) :=
    Nat.pow_dvd_pow 2 (by omega : 512+436*slot i≤512+436*slot n)
  apply scheduled
  · unfold date clock;omega
  rw [show date n m-clock (slot i)=clock (slot n)-clock (slot i)+span (slot n)*m by
    unfold date clock;omega]
  exact Nat.dvd_add (align h) (Nat.dvd_mul_right_of_dvd d _)

theorem simultaneous (p : Program) (c : Bool) (m : Nat) (h : i≤n) :
    Step (seed (sparse p) c) (date n m) (ray (slot i)) (eval p c i) (p i) := by
  rw [← encoded p c i,← found p i]
  exact timed _ _ _ h

end Rule30.Diamond
