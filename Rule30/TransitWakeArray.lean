import Rule30.TransitWakeRail

/-!
From *any* live left edge, every positive delay eventually yields
a permanent zero rail with a protected bit immediately beside it.
Doubling gives a new protected bit strictly farther right. There
are explicit finite calibration procedures for every requested
precision, without any hypothesis on the input to the right.
-/
namespace Rule30.Transit.Wake
open Carrier (ray Agree)
open Center (Edge)

def cost (p : Nat) := p*(bound p+1)

def differences (x : Row) (a : Int) (p : Nat) (k : Nat) :=
  ray x p (a+k) ^^ x (a+k)

def find (x : Row) (a : Int) (p : Nat) :=
  a+(Odometer.first (differences (ray x (cost p)) a p) (bound p) : Int)

def tap (x : Row) (a : Int) (i : Nat) := find x a (2^i)

variable {x : Row} {a j : Int} {p i : Nat}

theorem progress (e : Closed x p (a-1)) (pos : 0<p) (n : Nat) :
    Closed (ray x (p*n)) p (a+n-1) ∨
      ∃ j, a≤j ∧ j<a+n ∧ Rail (ray x (p*n)) p j := by
  induction n with
  | zero =>
    left
    rw [Nat.mul_zero,start]
    simpa using e
  | succ n ih =>
    rw [Nat.mul_succ,Carrier.add,show a+↑(n+1:Nat)-1=a+↑n by omega]
    rcases ih with l|⟨j,lo,hi,r⟩
    · by_cases q : Closed (ray (ray x (p*n)) p) p (a+n)
      · exact Or.inl q
      exact Or.inr ⟨a+n,by omega,by omega,(resolve l pos q).later p⟩
    exact Or.inr ⟨j,lo,by omega,r.later p⟩

theorem locate {N : Nat} (h : Rail x p j) (lo : a≤j) (hi : j≤a+N) :
    a+(Odometer.first (differences x a p) N : Int)=j := by
  let d := differences x a p
  let m := Odometer.first d N
  obtain ⟨le,low,last⟩ := Odometer.first_spec d N
  rcases Int.lt_trichotomy (a+↑m) j with l|l|l
  · have b : d m=false := by
      unfold d differences
      rw [h.before _ (by omega),Bool.xor_self]
    have q : m=N := last b
    omega
  · exact l
  have u : d (j-a).toNat=false := low _ (by change (j-a).toNat<m;omega)
  unfold d differences at u
  rw [show a+↑(j-a).toNat=j by omega] at u
  exact False.elim (h.mismatch ((show ∀ a b : Bool, (a ^^ b)=false → a=b by decide) _ _ u))

theorem found (e : Edge x a) (pos : 0<p) :
    a≤find x a p ∧ find x a p≤a+bound p ∧ Rail (ray x (cost p)) p (find x a p) := by
  have start₀ : Closed x p (a-1) := by
    intro j lo
    rw [(edge e _).2 _ (by omega),e.2 _ (by omega)]
  rcases progress start₀ pos (bound p+1) with c|⟨j,lo,hi,r⟩
  · exact False.elim (obstruction (edge e _) pos (c.lower (by omega)))
  have eq : find x a p=j := locate r lo (by omega)
  rw [eq]
  exact ⟨lo,by omega,r⟩

theorem ready (e : Edge x a) (i : Nat) :
    Rail (ray x (cost (2^i))) (2^i) (tap x a i) :=
  (found e (Nat.two_pow_pos i)).2.2

theorem ready_after (e : Edge x a) {t : Nat} (le : cost (2^i)≤t) :
    Rail (ray x t) (2^i) (tap x a i) := by
  have r := (ready e i).later (t-cost (2^i))
  rwa [← Carrier.add,Nat.add_sub_cancel' le] at r

theorem tap.next (e : Edge x a) (i : Nat) : tap x a i<tap x a (i+1) := by
  let t := max (cost (2^i)) (cost (2^(i+1)))
  have g := (ready_after e (i:=i) (t:=t) (Nat.le_max_left ..)).double
  have h := (ready_after e (i:=i+1) (t:=t) (Nat.le_max_right ..)).mismatch
  rw [Nat.pow_succ] at h
  exact Int.lt_of_not_ge (fun l => h (g _ l))

theorem tap.low (e : Edge x a) (i : Nat) : a+i≤tap x a i := by
  induction i with
  | zero => simpa only [Int.ofNat_zero,Int.add_zero,tap] using (found e (Nat.two_pow_pos 0)).1
  | succ i ih => have := tap.next e i;omega

end Rule30.Transit.Wake
