import Rule30.BobbinLogicReturnNormalPrice

/-!
A single survival-count inequality at depth n+1 suffices to bound
every positive representative of every action of mass at most m.
No program, clock or recurrence hypothesis is needed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal.Price
open Action (below rep)
open Stack (Same)
open Energy (mass alive)
open Branch (sec)
open Power (single volume)
set_option Elab.async false

variable {a b : Tape} {n k j : Nat}

def Beats (n k m : Nat) :=
  m * single (n+1) < Energy.count (n+1) alive (rep [0] k)

theorem Beats.le {x y : Nat} (h : Beats n k x) (u : y≤x) : Beats n k y :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ u) h

theorem drop (e : Same a b) (h : Beats n k (mass a)) (r : 0<k) (d : Nat)
    (g : ∃s : Tape,s.length ≤ d ∧ mass (below a s) < mass a) :
    ∃x y,Same x y ∧ mass x < mass a ∧ mass b+1 ≤ k^d*(mass y+1) := by
  induction d generalizing a b with
  | zero =>
    obtain ⟨s,l,m⟩ := g
    have z : s=[] := List.eq_nil_of_length_eq_zero (by omega)
    rw [z,below] at m
    exact False.elim (Nat.lt_irrefl _ m)
  | succ d ih =>
    have bound (p : Digit) : mass b+1 ≤ k * (mass (sec b p)+1) :=
      step e p (Nat.lt_of_le_of_lt (Power.union ..) h)
    by_cases z : ∃p,mass (sec a p) < mass a
    · obtain ⟨p,y⟩ := z
      refine ⟨sec a p,sec b p,e.sectionAt [p],y, Nat.le_trans (bound p) ?_⟩
      exact Nat.mul_le_mul_right _
        (show k≤k^(d+1) by simpa only [Nat.pow_one] using
          Nat.pow_le_pow_right r (show 1≤d+1 by omega))
    obtain ⟨_ | ⟨p,s⟩,l,m⟩ := g
    · exact False.elim (Nat.lt_irrefl _ m)
    have yes : ∀i,mass a≤mass (sec a i) := fun i =>
      Nat.le_of_not_lt (fun t => z ⟨i,t⟩)
    have f : mass (sec a p)=mass a := by
      have w := Energy.balance a p
      rw [Energy.flat yes p,Energy.flat yes (p-1)] at w
      exact Nat.add_right_cancel w
    rw [List.length_cons] at l
    obtain ⟨x,y,u,v,t⟩ := ih (a:=sec a p) (b:=sec b p) (e.sectionAt [p])
      (by rwa [f]) ⟨s,by omega,by rw [f];exact m⟩
    refine ⟨x,y,u,by rwa [f] at v, Nat.le_trans (bound p) ?_⟩
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Nat.mul_le_mul_left k t

/-- k copies of the single high suffice as the test, independently
of the choice of representative. The exponent uses the shrink bound
36j per strict mass decrease. -/
theorem estimate (e : Same a b) (h : Beats n k (mass a)) (r : 0<k)
    (u : mass a < 5^j) :
    mass b+1 ≤ k^(36*j*mass a) := by
  generalize eq : mass a = m at *
  induction m using Nat.strongRecOn generalizing a b with
  | ind m ih =>
    by_cases t : 0<m
    · obtain ⟨x,y,f,l,v⟩ := drop e (n:=n) (k:=k) (by rwa [eq]) r (36*j)
        (Energy.shrink a j (by omega) (by omega))
      have g := ih (mass x) (by omega) f rfl (h.le (by omega)) (by omega)
      have q := Nat.mul_le_mul_left (36*j) (show 1+mass x ≤ m by omega)
      rw [Nat.mul_add,Nat.mul_one] at q
      apply Nat.le_trans v
      apply Nat.le_trans (Nat.mul_le_mul_left _ g)
      rw [←Nat.pow_add]
      exact Nat.pow_le_pow_right r q
    have z := Stack.Countdown.empty e (by omega)
    rw [z,show m=0 by omega,Nat.mul_zero,Nat.pow_zero]
    exact Nat.le_refl _

theorem bounded (h : Beats n k (mass a)) (r : 0<k) : Bounded a :=
  ⟨k^(36*mass a*mass a),fun _ e =>
    Nat.le_trans (Nat.le_succ _) (estimate e h r (Energy.bound _))⟩

theorem ratio (h : mass a * single (n+1) < volume (n+1) [0]) : Bounded a :=
  bounded (k:=5^(n+1)) (n:=n) h (Nat.pow_pos (by decide))

theorem all (h : ∀m,∃n,m*single n < volume n [0]) (a : Tape) : Bounded a := by
  by_cases z : mass a=0
  · exact ⟨0,fun _ e => Nat.le_of_eq (Stack.Countdown.empty e z)⟩
  obtain ⟨_ | n,t⟩ := h (mass a)
  · rw [show single 0=1 by rfl,show volume 0 [0]=1 by rfl,Nat.mul_one] at t
    omega
  exact ratio t

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal.Price
