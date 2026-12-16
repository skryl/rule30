import Rule30.CanalClimbMargin
import Rule30.Front
import Rule30.Locality

/-! Exact criterion for trimming the initial patch. Compare the terminal
header with the freely evolved right source on the small overlap which
no change to the patch can reach. This also proves optimality on zeros. -/
namespace Rule30.CanalClimb
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

/-- Keep the entire initial source from r onward, and keep the intended
phase-zero clock through d. Only the open interval (d,r) may be written. -/
def Possible (y : Row) (d r : Int) (n : Nat) :=
  ∃ x : Row, Lower x d 0 ∧ (∀ i ≥ r, x i = y i) ∧ Installed x d n

/-- The rightmost part of the target, if any, is beyond the influence
of the initial strip. Number these bits backwards from the last one. -/
def Matches (y : Row) (d r : Int) (n : Nat) :=
  ∀ i : Nat, r+↑i ≤ d+107*↑n+93 →
    run y (16*n) (d+123*↑n+93-↑i) = Margin.digit i

variable {x y : Row} {d r : Int} {n : Nat}

theorem Possible.matches (h : Possible y d r n) : Matches y d r n := by
  obtain ⟨x,_,a,b⟩ := h
  intro i s
  apply Eq.trans _ (Margin.read b i)
  exact light_cone fun j l _ => (a j (by omega)).symm

theorem Matches.possible (h : Matches y d r n) : Possible y d r n := by
  let t := 16*n
  let z := run (mount y d n) t
  let x := Latch.fit y t (r+↑t-1) z
  obtain ⟨target,tail⟩ := Latch.fitted y t (r+↑t-1) z
  have known : ∀ i ≤ d+123*↑n+93, run x t i = z i := by
    intro i v
    by_cases w : i < r+↑t
    · unfold x
      rw [target]
      exact if_pos (by omega : i ≤ r+↑t-1)
    have a := tail t (by omega) i (by omega)
    apply a.trans
    let k := (d+123*↑n+93-i).toNat
    have b := h k (by unfold t at w;unfold k;omega)
    have e := Margin.read (installed y d n) k
    rw [show d+123*↑n+93-↑k=i by unfold k;omega] at b e
    exact b.trans e.symm
  have f : Installed x d n := by
    change (stage 0).At (run x t) (d+123*↑n)
    constructor
    · intro i
      rw [known _ (by omega)]
      exact (installed y d n).1 i
    intro i hi
    change i<93 at hi
    rw [known _ (by omega)]
    exact (installed y d n).2 i hi
  have a := through f (Nat.zero_le n)
  refine ⟨x,?_,fun i g => tail 0 (by omega) i (by omega),f⟩
  simpa only [Nat.mul_zero,Int.natCast_zero,Int.mul_zero,Int.add_zero,run] using a.1

theorem cut (y : Row) (d r : Int) (n : Nat) : Possible y d r n ↔ Matches y d r n :=
  ⟨Possible.matches,Matches.possible⟩

theorem blank (d r : Int) (n : Nat) :
    Possible (fun _ => false) d r n ↔ d+107*↑n+94 ≤ r := by
  rw [cut]
  constructor
  · intro h
    by_cases g : d+107*↑n+94 ≤ r
    · exact g
    have z (t : Nat) (i : Int) : run (fun _ => false) t i=false := by
      induction t generalizing i with
      | zero => rfl
      | succ t ih => rw [run,step,ih,ih,ih];rfl
    have n0 := h 0 (by omega)
    rw [z,show Margin.digit 0=true by decide] at n0
    exact False.elim (Bool.false_ne_true n0)
  intro h i a
  omega

/-- At fixed n the source immediately beyond the nominal patch determines
the entire installation. In particular, there is no remaining free bit
in the patch for a command that leaves the final prefix unchanged. -/
theorem Installed.rigid (a : Installed x d n) (b : Installed y d n)
    (u : ∀ i > d+107*↑n+93, x i = y i) : x=y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨j,h⟩ := exists_rightmost ne u
  have v : j ≤ d+107*↑n+93 := Int.le_of_not_gt fun g => h.1 (u _ g)
  let k := (d+107*↑n+93-j).toNat
  apply (h.after (16*n)).1
  rw [show j+↑(16*n:Nat)=d+123*↑n+93-↑k by unfold k;omega,
    Margin.read a, Margin.read b]

/-- Generate the full patch once and drop precisely its trailing
agreement with the chosen source. -/
theorem trim (y : Row) (d r : Int) (n : Nat) :
    Possible y d r n ↔ ∀ i≥r, mount y d n i=y i := by
  constructor
  · rintro ⟨x,_,a,b⟩ i g
    by_cases v : d+107*↑n+93 < r
    · exact (finite y d n).2 i (by omega)
    have eq := b.rigid (installed y d n) (fun j l =>
      (a j (by omega)).trans ((finite y d n).2 j l).symm)
    rw [←eq,a i g]
  exact fun a => ⟨_,(finite y d n).1,a,installed y d n⟩

end Rule30.CanalClimb
