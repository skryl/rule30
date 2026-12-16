import Rule30.PentaPostWest
import Rule30.PentaPathMotion

/-! A single prescribed late time per depth suffices for the
finite-state obstruction. This is the first recorded exposure at
each depth of the common trajectory, on arbitrary finite seeds
with blank east. -/
namespace Rule30.Penta.Post
set_option Elab.async false
variable {x : Row} {d t n m : Nat}

theorem reduce (a : Clear x) (e : d<n) (t : Nat) :
    read (trace x) d (2^n+t)=read (trace x) d t := by
  rw [exact a,exact a,Nat.add_comm]
  simpa only [Cascade.frame,Int.zero_add] using
    Cascade.prefix_period x 0 a n t d (by omega)

theorem room (e : 2≤d) : d<d*d := by
  have h := Nat.mul_le_mul_left d e
  omega

theorem full (e : 2≤d) (a : Clear x) (t : Nat) :
    read (trace x) d (Path.begin d+t)=read (trace x) d t :=
  reduce a (room e) t

theorem base_site (e : 2≤d) (a : Clear x) :
    Path.trace x (Path.begin d+1)=read (trace x) d 1 := by
  have g : 1<Path.begin d := by
    exact Nat.one_lt_two_pow (show d*d≠0 by have := room e;omega)
  have h := Path.double d
  rw [Path.trace,Path.site,Path.focus (d:=d) (by omega) (by omega),←exact a,full e a]

theorem base_log (cut : Nat) (b : Meter m) (mask : Nat → Nat → Bool) :
    ¬∀x,Clear x → Bounded x → ∀d≥cut,
      (trace x d ^^ mask d (b.code x d))=Path.trace x (Path.begin d+1) := by
  intro h
  apply past_clock (k:=1) (by decide) (cut+2) b (fun _ => 1) (fun _ _ => rfl) mask
  intro x a f d l
  have g := h x a f d (by omega)
  rw [base_site (by omega) a,read,Bool.xor_right_inj] at g
  exact g

end Rule30.Penta.Post
