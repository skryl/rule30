import Rule30.ForwardSlicePath
import Rule30.Center

/-!
A detector looks at a drifting position with a clock of modulus m.
In the impossibility direction it may inspect the entire translated
row, so it may also inspect its translated spacetime future. It may
even know the lag k behind the speed-one front. A positive test at
any admissible time counts.
-/
namespace Rule30.Transit.Bracket
open Ruler (frame)
open ForwardSlice (site Walk)

abbrev Test := Nat → Nat → Row → Prop

def slope (p q t : Nat) := t*q/p

def sees (d : Walk) (m : Nat) (A : Test) (x : Row) :=
  ∃ t, A (d t) (t%m) (frame x t)

def Band (p q W t k : Nat) := k*p≤t*q ∧ t*q<k*p+W

def across (p q W m : Nat) (A : Test) (x : Row) :=
  ∃ t k, Band p q W t k ∧ A k (t%m) (frame x t)

variable {p q W m a b t k : Nat} {A : Test}

theorem line (h : 0<p) : Band p q p t k ↔ slope p q t=k := by
  rw [Band,slope,←Nat.le_div_iff_mul_le h,
    show k*p+p=(k+1)*p by rw [Nat.succ_mul],←Nat.div_lt_iff_lt_mul h]
  omega

theorem narrow (h : 0<p) (x : Row) :
    across p q p m A x ↔ sees (slope p q) m A x := by
  constructor
  · rintro ⟨t,k,h',u⟩
    exact ⟨t,by rwa [(line h).mp h']⟩
  rintro ⟨t,u⟩
  exact ⟨t,_,(line h).mpr rfl,u⟩

theorem choice (h : Band p q W t k) (e : (a+b)*q≤W) :
    Band p q W (t+a) k ∨ (b≤t ∧ Band p q W (t-b) k) := by
  rw [Nat.add_mul] at e
  unfold Band at *
  by_cases u : (t+a)*q<k*p+W
  · exact .inl ⟨by rw [Nat.add_mul];omega,u⟩
  rw [Nat.add_mul] at u
  have l : b≤t := by
    apply Classical.byContradiction
    intro g
    have pos : 0<q := by
      cases q with
      | zero => simp at u; omega
      | succ q => omega
    have := Nat.mul_lt_mul_of_pos_right (show t<b by omega) pos
    omega
  exact .inr ⟨l,by rw [Nat.sub_mul];omega⟩

theorem align {u i : Nat} (e : u%m=i%m) (s : Nat) : (u+s)%m=(i+s)%m := by
  rw [←Nat.mod_add_mod u,e,Nat.mod_add_mod]

theorem shifted {x y z : Row}
    (first : frame x a=y) (last : frame y b=z) (e : (a+b)*q≤W)
    (am : a%m=0) (bm : b%m=0) (hit : across p q W m A y) :
    across p q W m A x ∨ across p q W m A z := by
  obtain ⟨t,k,h,u⟩ := hit
  rcases choice h e with f|⟨l,g⟩
  · refine .inl ⟨t+a,k,f,?_⟩
    rw [Nat.add_comm t,Nat.add_mod,am,Nat.zero_add,Nat.mod_mod,Ruler.add,first]
    exact u
  refine .inr ⟨t-b,k,g,?_⟩
  have c : (t-b)%m=t%m := by
    have d := align (show b%m=0%m by rw [bm,Nat.zero_mod]) (t-b)
    rwa [Nat.add_sub_cancel' l,Nat.zero_add,eq_comm] at d
  rw [c,←last,←Ruler.add,Nat.add_sub_cancel' l]
  exact u

/-- Every test of a translated spacetime patch at a chosen offset is
an instance, even without a bound on its spatial or temporal extent. -/
def future (o : Int) (k : Nat) (y : Row) :=
  fun n : Nat => fun j : Int => run y n (o-↑k+j)

theorem raw (o : Int) (d : Walk) (x : Row) (t n : Nat) (j : Int) :
    future o (d t) (frame x t) n j=run x (t+n) (site o d t+j) := by
  rw [future,site,show o-↑(d t)+↑t+j=o-↑(d t)+j-↑n+↑(t+n:Nat) by omega]
  change _=frame x (t+n) _
  rw [Ruler.add,frame,Int.sub_add_cancel]

end Rule30.Transit.Bracket
