import Rule30.TransitRouterMachine

/-!
A selected pulse reaches D and complements it. By the next crossing
the resulting bit, up to one fixed polarity, has controlled a new
pulse. The polarity is a property of the base, independent of the
program bit and of the initial data.
-/
namespace Rule30.Transit.Router.Base
open Ruler Panel
open HeadContact (Train Reaches Clear probe write reaches_iff)

variable (s : Base)

def c := s.e.duration s.i

def wait := s.c+((s.r+s.p-s.c)%s.p)

def polarity := s.d s.c ^^ s.d s.wait

theorem timely : s.c≤s.wait ∧ s.wait<s.c+s.p := by
  have h := Nat.mod_lt (s.r+s.p-s.c) s.positive
  unfold wait
  omega

theorem residue (b : Bool) : s.wait%s.p=s.stage b%s.p := by
  have t : s.c≤s.p := (s.e.timely s.i).2.1
  rw [wait,Nat.add_mod_mod,Nat.add_sub_of_le (by omega),Nat.add_mod_right,stage]
  split
  · rw [Nat.add_mod_right]
  rfl

theorem aligned_after {b : Bool} {t : Nat} (v : s.p ∣ s.stage b+1+t) :
    s.p ∣ t+s.wait+1 := by
  rw [Nat.dvd_iff_mod_eq_zero,show t+s.wait+1=s.wait+(1+t) by omega,Nat.add_mod,
    s.residue b,← Nat.add_mod,← Nat.add_assoc]
  exact Nat.mod_eq_zero_of_dvd v

theorem path {x : Row} (h : s.e.Armed s.i x) :
    frame x s.wait s.j=(write x s.e.site (s.e.distance s.i) ^^ s.polarity) := by
  have a : Matches x s.e.seed s.j := h
  have u := a.polar s.wait
  have v := a.polar s.c
  rw [← v] at u
  exact (show ∀ a b c d : Bool, (a ^^ b)=(c ^^ d) → a=(c ^^ (d ^^ b)) by decide)
    _ _ _ _ u

namespace Live
variable {s} {b : Bool} {x : Row} {t : Nat}

theorem armed (h : s.Live b x t) (v : s.p ∣ s.stage b+1+t) :
    s.e.Armed s.i x := by
  obtain ⟨k,u⟩ := v
  have a := h.parent
  rw [u,p,Train.spacing,Nat.mul_assoc] at a
  exact fun j l => (a j (by unfold q Base.j;omega)).trans (s.e.armed _ _ j l)

theorem wire (h : s.Live b x t) (v : s.p ∣ s.stage b+1+t) :
    let d := s.e.distance s.i
    let y := frame x s.wait
    let w := write x s.e.site d
    Reaches x s.e.site d ∧ w= !probe x s.e.site d ∧
      y (s.j+1)=false ∧ y s.j=(w ^^ s.polarity) ∧ y s.q=b ∧
      frame x (s.wait+1) s.q=(b ^^ (w ^^ s.polarity)) ∧
      frame x (s.wait+s.p+1) s.q= !frame x (s.wait+1) s.q := by
  have a := h.armed v
  have d := s.path a
  obtain ⟨k,u⟩ := s.aligned_after v
  have c := (h.time s.wait).before u
  have z := (h.time (s.wait+s.p)).before (n:=k+1)
    (by rw [Nat.mul_succ,← u];omega)
  refine ⟨a.reaches,a.cycle.2.2,c.1,d,c.2.2.1,?_,?_⟩
  · rw [add,s.gate _ c.1,c.2.2.1,d]
  rw [add,z.2.2.2.1,add,c.2.2.2.1,Junction.next]

theorem reaches (h : s.Live b x t) {m : Nat} (a : s.stage b+1+t=s.e.period*m) :
    Reaches x s.e.site (s.e.distance s.i) ↔ s.p ∣ s.e.period*m := by
  have k := h.parent
  rw [a] at k
  change Matches x (s.e.phase m) s.q at k
  have z := s.below
  have c : x s.e.site=true := (k _ (by unfold q;omega)).trans (s.e.pulse m)
  have d : Clear x s.e.site (s.e.distance s.i) ↔
      Clear (s.e.phase m) s.e.site (s.e.distance s.i) := by
    have eq (i : Int) (u : s.e.site-↑(s.e.distance s.i)<i) : x i=s.e.phase m i :=
      k _ (by unfold q j Train.ray;omega)
    exact ⟨fun r i u l => (eq i u).symm.trans (r _ u l),
      fun r i u l => (eq i u).trans (r _ u l)⟩
  rw [reaches_iff c,d,← reaches_iff (s.e.pulse m),Train.scheduled,p,Train.spacing]
  exact ⟨Nat.mul_dvd_mul_left _,Nat.dvd_of_mul_dvd_mul_left s.e.active⟩

end Live
end Rule30.Transit.Router.Base
