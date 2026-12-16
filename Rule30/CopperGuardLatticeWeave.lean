import Rule30.CopperGuardLatticeFork

/-! Concatenate equal-length cycles according to arbitrary data,
including infinite streams. A finite nonblank input always has
the same eventual eastern background. -/
namespace Rule30.Copper.GuardLattice
open Coupler.Wicket
open Coupler.Wicket.Dual (Digit cell combine target trace pass)
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option maxHeartbeats 560000
set_option Elab.async false


variable {m d n p : Nat} {g : Graph (Fin m)} {z : Nat → Fin m} {u : Fin m}
variable {f : Bool → Nat → Fin m}

def weave (f : Bool → Nat → Fin m) (n : Nat) (b : Nat → Bool) (i : Nat) :=
  f (b (i/n)) (i%n)

theorem Fork.weaves (h : Fork g u n p f) (b : Nat → Bool) :
    Walk g.east (weave f n b) := by
  have l := h.1
  have dn : 0<n := by omega
  intro i
  have q := Nat.mod_lt i dn
  have v := (h.2 (b (i/n))).1 (i%n)
  rw [weave,weave,←Nat.mod_add_mod]
  by_cases r : i%n+1<n
  · have k : ¬n∣i+1 := by
      intro t
      have a := Nat.mod_eq_zero_of_dvd t
      rw [←Nat.mod_add_mod,Nat.mod_eq_of_lt r] at a
      omega
    rw [Nat.mod_eq_of_lt r,Nat.succ_div,if_neg k,Nat.add_zero]
    exact v
  rw [show i%n+1=n by omega,Nat.mod_self,(h.2 _).2.1]
  rwa [show i%n+1=n by omega,(h.2 _).2.2.1] at v

theorem Fork.symbol (h : Fork g u n p f) (b : Nat → Bool) (i : Nat) :
    cell (g.code (weave f n b (n*i+p)))=b i := by
  have l := h.1
  rw [weave,Nat.mul_add_div (by omega),Nat.mul_add_mod,
    Nat.div_eq_of_lt l,Nat.add_zero,Nat.mod_eq_of_lt l]
  exact (h.2 _).2.2.2

def build (z : Nat → Fin m) (d n : Nat) (f : Bool → Nat → Fin m) (b : Nat → Bool) :=
  follow z d (weave f n b)

theorem Fork.load (h : Fork g (z d) n p f) (e : Walk g.east z) (b : Nat → Bool) :
    Walk g.east (build z d n f b) ∧ build z d n f b 0=z 0 := by
  have a : z d=weave f n b 0 := by
    rw [weave,Nat.zero_mod]
    exact (h.2 _).2.1.symm
  exact ⟨e.append (h.weaves b) a,beginning a⟩

theorem Fork.literal (h : Fork g (z d) n p f) (b : Nat → Bool) (i : Nat) :
    cell (g.code (build z d n f b (d+n*i+p)))=b i := by
  rw [build,follow,if_neg (by omega),show d+n*i+p-d=n*i+p by omega,h.symbol]

theorem Fork.background (h : Fork g (z d) n p f) (b : Nat → Bool) (k i : Nat)
    (r : ∀j≥k,b j=false) (l : d+n*k≤i) :
    build z d n f b i=f false ((i-d)%n) := by
  have a := h.1
  have e := Nat.div_add_mod (i-d) n
  have y := Nat.mod_lt (i-d) (show 0<n by omega)
  have v : k≤(i-d)/n := by
    apply Classical.byContradiction
    intro t
    have z := Nat.mul_le_mul_left n (show (i-d)/n+1≤k by omega)
    rw [Nat.mul_succ] at z
    omega
  rw [build,follow,if_neg (by omega),weave,r _ v]

end Rule30.Copper.GuardLattice
