import Rule30.FourStream

/-!
Place zero digits between active slots. They transport the
borrow unchanged. Dyadic recurrence along the original rays
then brings all digits through a chosen slot into step.
-/
namespace Rule30.Four
open Diamond (Digits borrow)
open Diagonal.Packets.Ground (right)
open Twice (carry_step)

def span (k : Nat) := 2^(1024+500*k)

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

private def scan (p : Digits) (j : Nat) : Nat → Bool
  | 0 => if slot 0=j then p 0 else false
  | i+1 => if slot (i+1)=j then p (i+1) else scan p j i

def sparse (p : Digits) (j : Nat) := scan p j j

theorem found (p : Digits) (i : Nat) : sparse p (slot i)=p i := by
  have e (n : Nat) (h : i≤n) : scan p (slot i) n=p i := by
    induction n with
    | zero => rw [show i=0 by omega,scan,if_pos rfl]
    | succ n ih =>
      by_cases eq : i=n+1
      · rw [eq,scan,if_pos rfl]
      rw [scan,if_neg (Nat.ne_of_gt (growing (show i<n+1 by omega)))]
      exact ih (by omega)
  exact e _ (lower i)

theorem filler (p : Digits) (h : ∀ l,slot l=j → p l=false) : sparse p j=false := by
  have e (m : Nat) : scan p j m=false := by
    induction m with
    | zero => rw [scan];split <;> first | rfl | apply h;assumption
    | succ m ih =>
      rw [scan]
      split
      · apply h;assumption
      exact ih
  exact e j

theorem gap (p : Digits) (h : slot i<j) (u : j<slot (i+1)) :
    sparse p j=false := by
  apply filler
  intro l hl
  by_cases b : l≤i
  · have := monotone b;omega
  have := monotone (show i+1≤l by omega)
  omega

theorem encoded (p : Digits) (i : Nat) :
    borrow (sparse p) true (slot i)=borrow p true i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e (j : Nat) (l : slot i<j) (u : j≤slot (i+1)) :
        borrow (sparse p) true j=borrow p true (i+1) := by
      induction j with
      | zero => omega
      | succ j prev =>
        by_cases eq : j=slot i
        · rw [eq,carry_step,found,ih,carry_step]
        rw [carry_step,gap p (show slot i<j by omega) (by omega),prev (by omega) (by omega)]
        cases borrow p true (i+1) <;> rfl
    exact e _ (growing (Nat.lt_succ_self i)) (Nat.le_refl _)

theorem align {i n : Nat} (h : i≤n) : span (slot i) ∣ clock (slot n)-clock (slot i) := by
  induction n with
  | zero => rw [show i=0 by omega];simp
  | succ n ih =>
    by_cases eq : i=n+1
    · rw [eq];simp
    have le : i≤n := by omega
    have u := monotone le
    have d : span (slot i) ∣ span (slot n) :=
      Nat.pow_dvd_pow 2 (by omega : 1024+500*slot i≤1024+500*slot n)
    have e : clock (slot (n+1))=clock (slot n)+324*span (slot n) := by
      unfold clock;rw [slot];omega
    rw [show clock (slot (n+1))-clock (slot i) =
      clock (slot n)-clock (slot i)+324*span (slot n) by
        rw [e];unfold clock;omega]
    exact Nat.dvd_add (ih le) (Nat.dvd_mul_left_of_dvd d _)

def epoch (n m : Nat) := clock (slot n)+span (slot n)*m

theorem repeat_at (u v : Bool) (p : Digits) (k t m : Nat) (i : Int)
    (ge : addr k≤i) :
    right (seed u v p) (t+span k*m) i=right (seed u v p) t i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,← ih]
    have e := Cascade.prefix_period (seed u v p) 79 (fun j h => blank u v p j (by omega))
      (1024+500*k) (t+span k*m) (79-i) (by unfold addr edge at ge;omega)
    unfold Cascade.frame at e
    rw [show 79+↑(t+span k*m+2^(1024+500*k):Nat)-(79-i)=i+↑(t+span k*m+span k:Nat)
        by unfold span;omega,
        show 79+↑(t+span k*m:Nat)-(79-i)=i+↑(t+span k*m:Nat) by omega] at e
    exact e

theorem sync (u v : Bool) (p : Digits) (m : Nat) {i n : Nat} (h : i≤n)
    (t : Nat) (j : Int) (ge : addr (slot i)≤j) :
    right (seed u v p) (epoch n m+t) j=right (seed u v p) (clock (slot i)+t) j := by
  have z := monotone h
  have le : clock (slot i)≤epoch n m := by unfold epoch clock;omega
  have div : span (slot i) ∣ span (slot n) :=
    Nat.pow_dvd_pow 2 (by omega : 1024+500*slot i≤1024+500*slot n)
  have e : span (slot i) ∣ epoch n m-clock (slot i) := by
    rw [show epoch n m-clock (slot i)=clock (slot n)-clock (slot i)+span (slot n)*m by
      unfold epoch clock;omega]
    exact Nat.dvd_add (align h) (Nat.dvd_mul_right_of_dvd div _)
  obtain ⟨q,hq⟩ := e
  rw [show epoch n m+t=clock (slot i)+t+span (slot i)*q by omega]
  exact repeat_at _ _ _ _ _ _ _ ge

end Rule30.Four
