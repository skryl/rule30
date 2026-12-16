import Rule30.FiniteDriver

/-! Finite observers with one tick per unit of elapsed time. The
extra bit records whether the observer reported at any tick between
two pulses, including the first pulse but excluding the second. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
open FiniteDriver
set_option Elab.async false

def common : Nat → Nat
  | 0 => 1
  | n+1 => common n*(n+1)

theorem positive (n : Nat) : 0<common n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos _)

theorem divides {d : Nat} (p : 0<d) (n : Nat) (h : d≤n) : d ∣ common n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [common]
    by_cases u : d=n+1
    · rw [u];exact Nat.dvd_mul_left _ _
    exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _

variable (m : Machine)

abbrev size := m.state.count*2
abbrev Mark := m.state.Val × Bool

def wait (x : Mark m) : Nat → Mark m
  | 0 => x
  | t+1 =>
    let y := wait x t
    (m.next y.1 false, y.2 || m.out y.1 false)

def packet (q : m.state.Val) (d : Nat) :=
  wait m (m.next q true,m.out q true) (d-1)

theorem loop (x : Mark m) :
    ∃a d,0<d ∧ a+d≤size m ∧ ∀t,a≤t → wait m x (t+d)=wait m x t := by
  let s := joint m.state (bit false)
  obtain ⟨a,b,l,h,z⟩ := Cascade.duplicate (size m) (fun i => s.key (wait m x i))
    (fun i => s.below _)
  have e : wait m x a=wait m x b := s.inject _ _ z
  have f (k : Nat) : wait m x (a+k)=wait m x (b+k) := by
    induction k with
    | zero => exact e
    | succ k ih =>
      rw [←Nat.add_assoc,←Nat.add_assoc,wait,wait,ih]
  refine ⟨a,b-a,by omega,by omega,?_⟩
  intro t p
  have u := f (t-a)
  rw [show a+(t-a)=t by omega,show b+(t-a)=t+(b-a) by omega] at u
  exact u.symm

theorem many (x : Mark m) (n k : Nat) (g : size m≤n) (s : common (size m) ∣ k) :
    wait m x (n+k)=wait m x n := by
  obtain ⟨a,d,p,h,y⟩ := loop m x
  obtain ⟨u,rfl⟩ := Nat.dvd_trans (divides p (size m) (by omega)) s
  clear s
  induction u with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ u ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,y _ (by omega),ih]

theorem equal (q : m.state.Val) (d e : Nat)
    (p : size m<d) (u : size m<e) (h : common (size m) ∣ d) (r : common (size m) ∣ e) :
    packet m q d=packet m q e := by
  let x : Mark m := (m.next q true,m.out q true)
  have a := many m x (d-1) e (by omega) r
  have b := many m x (e-1) d (by omega) h
  rw [show d-1+e=e-1+d by omega] at a
  exact a.symm.trans b

end Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
