import Rule30.CanalClimbFace
import Rule30.WatchHeadCanalFit

/-! Splice the construction to any moving row. A finite strip
supplies the repairs. The original eastern data stay on their rays. -/
namespace Rule30.CanalClimb
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Ancestry

def mount (x : Row) (d : Int) (n : Nat) :=
  let b := d+123*↑n
  Latch.fit x (16*n) (b+93) (lay b 0 (stage 0).word)

variable (x : Row) (d : Int) (n : Nat)

theorem installed : Installed (mount x d n) d n := by
  unfold Installed mount
  dsimp only
  rw [(Latch.fitted ..).1]
  constructor
  · intro i
    exact (if_pos (by omega : d+123*↑n-↑i≤d+123*↑n+93)).trans
      (lower (d+123*↑n) 0 (stage 0).word i)
  intro i hi
  change i<93 at hi
  exact ((if_pos (by omega : d+123*↑n+1+↑i≤d+123*↑n+93)).trans
    (upper (d+123*↑n) 0 (stage 0).word i)).symm

theorem stream (u : Nat) (v : u≤16*n) (i : Int)
    (h : d+107*↑n+93+↑u<i) : run (mount x d n) u i=run x u i := by
  let b : Int := d + 123 * (n : Int)
  have e := (Latch.fitted x (16*n) (b+93) (lay b 0 (stage 0).word)).2
  exact e u v i (by unfold b;omega)

theorem start : (stage 0).At (mount x d n) d := by
  have a := through (installed x d n) (Nat.zero_le n)
  simpa only [Nat.mul_zero,Int.natCast_zero,Int.mul_zero,Int.add_zero,run] using a

theorem finite :
    Lower (mount x d n) d 0 ∧ ∀ i>d+107*↑n+93, mount x d n i=x i :=
  ⟨(start x d n).1,fun i l => stream x d n 0 (by omega) i (by omega)⟩

theorem Installed.dark {x : Row} {d : Int} {n : Nat} (h : Installed x d n)
    (m t : Nat) (l : t<16*n) : ¬hit (run x t) (d-41*↑m) := by
  let i := t%16
  let j := t/16
  have a := h.exact (j:=j) (i:=i) (by unfold j;omega) (by unfold i;omega)
  rw [show 16*j+i=t by unfold j i;omega] at a
  let r := 3*j+built i+m
  rw [show d-41*↑m=d+123*↑j+41*↑(built i)-41*↑r by unfold r;omega]
  cases r with
  | zero => simpa using a.2.1
  | succ k => exact a.1.far k

end Rule30.CanalClimb
