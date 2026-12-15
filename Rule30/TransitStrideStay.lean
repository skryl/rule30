import Rule30.TransitStrideClock
import Rule30.ForwardSliceRoute

/-!
A sufficient visit length at depth k, allowing arbitrary fixed spatial
and temporal offsets and an arbitrary finite clock. ForwardSlice's
prescribed logarithmic lag has such visits at every large depth.
-/
namespace Rule30.Transit.Stride
open ForwardSlice (Walk lag span)
open Ruler (frame)

def Stays (d : Walk) := ∀ c : Nat, ∃ K : Nat, ∀ k≥K, ∃ L : Nat,
    ∀ i<4^((k+2)/3)*c, d (L+i)=k

theorem prescribed : Stays lag := by
  intro c
  refine ⟨3*c+3,?_⟩
  intro k h
  refine ⟨span k,?_⟩
  intro i b
  have v : 4^((k+2)/3)*c≤span k := by
    have e : c≤2^c := Nat.le_of_lt (Nat.lt_two_pow_self)
    have g := Nat.mul_le_mul_left (4^((k+2)/3)) e
    apply Nat.le_trans g
    rw [span,show 4=2^2 by decide,←Nat.pow_mul,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply ForwardSlice.band (Nat.le_add_right _ _)
  rw [ForwardSlice.expand]
  omega

def Common (p n u v : Nat) :=
  ∃ c e f : Nat, u=c+p*2^n*e ∧ v=c+p*2^n*f

variable {x : Row} {a : Int} {p n m u v : Nat}

theorem Common.symm (h : Common p n u v) : Common p n v u := by
  obtain ⟨c,e,f,l,r⟩ := h
  exact ⟨c,f,e,r,l⟩

theorem Common.reduce (h : Common p n u v) (l : m≤n) : Common p m u v := by
  obtain ⟨c,e,f,rfl,rfl⟩ := h
  refine ⟨c,2^(n-m)*e,2^(n-m)*f,?_,?_⟩ <;>
    rw [←Nat.mul_assoc (p*2^m),Nat.mul_assoc p (2^m),←Nat.pow_add,Nat.add_sub_cancel' l]

theorem Common.congruent (h : Common p n u v) (l : m≤n) :
    u%(p*2^m)=v%(p*2^m) := by
  obtain ⟨c,e,f,rfl,rfl⟩ := h.reduce l
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]

theorem Common.aligned (h : Common p n u v) (l : m≤n) (pm : 0<m) (pp : 0<p) (k : Nat) :
    Align m (p*2^k) u v := by
  obtain ⟨c,e,f,rfl,rfl⟩ := h.reduce l
  exact ((Align.extra pm p k c e).symm (Nat.mul_pos pp (Nat.two_pow_pos _))).trans
    (Align.extra pm p k c f)

theorem Repeat.modulo (h : Repeat x p a) (t : Nat) (j : Int) (l : a≤j) :
    frame x t j=frame x (t%p) j := by
  conv => lhs;rw [←Nat.mod_add_div t p]
  exact (h.multiple _).later _ _ l

theorem Repeat.same (h : Repeat x p a) {t s : Nat} (e : t%p=s%p) (j : Int) (l : a≤j) :
    frame x t j=frame x s j := by
  rw [h.modulo _ j l,h.modulo s j l,e]

def exponent (e k : Nat) := 2*(e+(k+2)/3)

theorem depth (h : Repeat x p a) (even : p%2=0) (b : Int) (z k : Nat) :
    Repeat x (p*2^exponent (a-b+z).toNat k) (b-k-z) := by
  rw [exponent,Nat.pow_mul,show 2^2=4 by decide,Nat.mul_comm]
  apply (h.stride even _).shrink
  omega

theorem Stays.visit {d : Walk} (h : Stays d) (p m e : Nat) :
    ∃ K : Nat, ∀ k≥K, ∃ L : Nat, ∀ i<p*2^exponent e k*m, d (L+i)=k := by
  obtain ⟨K,b⟩ := h (p*4^e*m)
  refine ⟨K,fun k l => ?_⟩
  simpa only [exponent,Nat.pow_mul,show 2^2=4 by decide,Nat.pow_add,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using b k l

end Rule30.Transit.Stride
