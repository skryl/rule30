import Rule30.CouplerStripeSwitchTowerMark

/-! Search uses only samples from the initial row and forward
Rule 30. Its finite upper bound follows from the preceding flip. -/
namespace Rule30.WriteChain.Switch.Tower
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Clock (Returns bound)

variable {x : Row} {i : Int} {p q s : Nat}

theorem promote (h : Returns x i s q) (u : 0<q)
    (f : ray x (s+q+q) (i+1)≠ray x (s+q) (i+1)) : Mark x (i+1) s q := by
  have first : ray x (s+q) (i+1)≠ray x s (i+1) :=
    fun e => f ((h.extend e).later (Nat.le_add_right _ _) _ (Int.le_refl _))
  have both : Returns x (i+1) s (q+q) := by
    refine Returns.extend (by simpa only [Nat.mul_two] using h.times 2) ?_
    rw [←Nat.add_assoc]
    exact (show ∀a b c : Bool,a≠b → b≠c → a=c by decide) _ _ _ f first
  refine ⟨u,by rw [Int.add_sub_cancel];exact h,?_⟩
  intro t l
  apply (show ∀a b : Bool,a≠b → a=(!b) by decide)
  intro g
  have y : t≤s+(q+q)*t := by
    have a := Nat.mul_le_mul_right t (show 1≤q+q by omega)
    omega
  have v := ((h.later l).extend g).later y _ (Int.le_refl _)
  rw [show s+(q+q)*t+q=s+q+(q+q)*t by omega,
    (both.later (Nat.le_add_right s q)).times t _ (Int.le_refl _),
    both.times t _ (Int.le_refl _)] at v
  exact first v

def search (x : Row) (q : Nat) (i : Int) (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    if Carrier.sample x (s+q+q) (i+1)=Carrier.sample x (s+q) (i+1)
    then search x q (i+1) (s+q) n+1 else 0

def Check (x : Row) (q : Nat) (i : Int) (s n g : Nat) : Prop :=
  (g=n ∧ Returns x (i+↑g) (s+q*g) q) ∨
    (g<n ∧ Mark x (i+↑g+1) (s+q*g) q)

theorem checked (h : Returns x i s q) (u : 0<q) (n : Nat) :
    Check x q i s n (search x q i s n) := by
  induction n generalizing i s with
  | zero => left;exact ⟨rfl,by simpa [search] using h⟩
  | succ n ih =>
    rw [search,Carrier.sample_eq,Carrier.sample_eq]
    split
    · rename_i e
      have a := ih ((h.later (Nat.le_add_right s q)).extend e)
      let g := search x q (i+1) (s+q) n
      change Check x q (i+1) (s+q) n g at a
      change Check x q i s (n+1) (g+1)
      unfold Check
      rw [show i+↑(g+1:Nat)=i+1+↑g by omega,Nat.mul_succ,show s+(q*g+q)=s+q+q*g by omega]
      rcases a with a|a
      · exact Or.inl ⟨congrArg Nat.succ a.1,a.2⟩
      exact Or.inr ⟨Nat.succ_lt_succ a.1,a.2⟩
    rename_i f
    right
    exact ⟨by omega,by simpa using promote h u f⟩

def skip (x : Row) (q : Nat) (i : Int) (s : Nat) := search x q i s (bound q)

theorem Mark.next (h : Mark x i s p) :
    let q := p+p
    let n := skip x q i s
    n<bound q ∧ Mark x (i+↑n+1) (s+q*n) q := by
  rcases checked h.twice (by have z:=h.pos;omega) (bound (p+p)) with a|a
  · have y := a.2
    rw [a.1] at y
    exact False.elim (h.boundary _ (by have z:=h.pos;omega) _ y)
  exact a

end Rule30.WriteChain.Switch.Tower
