import Rule30.Period20MemoryBankDrive
import Rule30.RulerCarry

/-! At any common phase, every finite setting of the chosen tap and the following taps occurs exactly once per block of consecutive visits. No digits are edited. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

namespace Bank
open Packet (Has trit)

open Ruler (Engine site)

def rowAt (e : Engine) (i t m : Nat) := frame e.x (e.spacing i*m+t)

def Shows (e : Engine) (i t m n : Nat) (f : Nat → Bool) : Prop :=
  ∀k<n,rowAt e i t m (site (e.tap (i+k)))=f k

variable (e : Engine) (i t : Nat)

theorem cross (m n : Nat) :
    Rightmost (rowAt e i t (m+2^n)) (rowAt e i t m) (site (e.tap (i+n))) := by
  have g : e.spacing i*2^n=e.spacing (i+n) := by
    rw [Engine.spacing,Engine.spacing,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc]
  rw [rowAt,Nat.mul_add,g,Nat.add_comm (e.spacing i*m),Nat.add_assoc]
  exact e.shift _ _

theorem deeper {r s : Nat} (h : r<s) : site (e.tap s)<site (e.tap r) := by
  have a : e.tap r<e.tap s := by
    induction s with
    | zero => omega
    | succ s ih =>
      by_cases u : r=s
      · rw [u];exact e.grows _
      exact Nat.lt_trans (ih (by omega)) (e.grows s)
  unfold site
  omega

variable {e i t} {m n : Nat} {f : Nat → Bool}

theorem Shows.lower (h : Shows e i t m (n+1) f) : Shows e i t m n f :=
  fun k l => h k (by omega)

theorem Shows.extend (h : Shows e i t m n f)
    (v : rowAt e i t m (site (e.tap (i+n)))=f n) : Shows e i t m (n+1) f := by
  intro k l
  by_cases p : k=n
  · rwa [p]
  exact h k (by omega)

theorem switched :
    Shows e i t (m+2^n) n f ↔ Shows e i t m n f := by
  have a (k : Nat) (l : k<n) := (cross e i t m n).2 _ (deeper e (r:=i+k) (by omega))
  exact ⟨fun h k l => (a k l).symm.trans (h k l),fun h k l => (a k l).trans (h k l)⟩

theorem once (e : Engine) (i t a n : Nat) (f : Nat → Bool) :
    ∃r : Nat, (r<2^n ∧ Shows e i t (a+r) n f) ∧
      ∀s : Nat, s<2^n ∧ Shows e i t (a+s) n f → s=r := by
  induction n with
  | zero =>
    refine ⟨0,⟨by decide,fun _ h => False.elim (by omega)⟩,?_⟩
    rintro r ⟨l,_⟩
    rw [Nat.pow_zero] at l
    omega
  | succ n ih =>
    rw [Nat.pow_succ]
    obtain ⟨r,⟨l,p⟩,u⟩ := ih
    have q : Shows e i t (a+(r+2^n)) n f := by rw [←Nat.add_assoc,switched];exact p
    have d : rowAt e i t (a+(r+2^n)) (site (e.tap (i+n)))≠
             rowAt e i t (a+r) (site (e.tap (i+n))) := by
      rw [←Nat.add_assoc]
      exact (cross e i t (a+r) n).1
    have candidates (s : Nat) (b : s<2^n*2 ∧ Shows e i t (a+s) (n+1) f) :
        s=r ∨ s=r+2^n := by
      have w := b.2.lower
      by_cases z : s<2^n
      · exact .inl (u s ⟨z,w⟩)
      have v : Shows e i t (a+(s-2^n)) n f := by
        rw [←switched,show a+(s-2^n)+2^n=a+s by omega]
        exact w
      have eq := u (s-2^n) ⟨by omega,v⟩
      exact .inr (by omega)
    by_cases v : rowAt e i t (a+r) (site (e.tap (i+n)))=f n
    · refine ⟨r,⟨by omega,p.extend v⟩,?_⟩
      intro s b
      rcases candidates s b with rfl|rfl
      · rfl
      exact False.elim (d ((b.2 n (by omega)).trans v.symm))
    have j := (show ∀a b c : Bool,a≠b → b≠c → a=c by decide) _ _ _ d v
    refine ⟨r+2^n,⟨by omega,q.extend j⟩,?_⟩
    intro s b
    rcases candidates s b with rfl|rfl
    · exact False.elim (v (b.2 n (by omega)))
    rfl

end Bank

end Rule30.Period20.Memory
