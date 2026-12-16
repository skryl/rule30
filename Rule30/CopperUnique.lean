import Rule30.CopperPacket
import Rule30.CopperQuiet

/-! The complete 30-cell sender including its clock half-line can
occur at most once on the entire spacetime diagram, regardless of
the location, phase, input value, or unrestricted eastern suffix. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

variable {x : Row} {d e : Int} {p T U : Nat}

theorem noEast (h : Coupler.Panel x d) (g : Lower (run x T) e p) : e≤d := by
  cases a : x (d+31) with
  | false => exact cannotFollow h a g
  | true =>
    apply Int.le_of_not_gt
    intro l
    obtain ⟨k,v,w⟩ := lined h.1 g
    have z := Coupler.downstream g (k-1).toNat
    rw [show e-41*↑(k-1).toNat=d+41 by omega] at z
    exact (quietBarrier h a T).1 (z.phase (by omega))

theorem singleQuiet (h : Coupler.Panel x d) (a : x (d+31)=true)
    (g : Coupler.Panel (run x T) e) : T=0 ∧ e=d := by
  have z := Coupler.rhythm h.1 T (fun t _ => by simpa using (h.block a).1 0 t)
  have l := noEast (T:=0) g z
  have m := noEast h g.1
  have v : e=d := by omega
  rw [v] at g
  exact ⟨Nat.eq_zero_of_not_pos (fun r => (quietBarrier h a T).2 r g),v⟩

theorem singlePanel (h : Coupler.Panel x d) (g : Coupler.Panel (run x T) e) :
    T=0 ∧ e=d := by
  cases a : x (d+31) with
  | false => exact singlePacket h a g
  | true => exact singleQuiet h a g

theorem uniquePanel (h : Coupler.Panel (run x T) d) (g : Coupler.Panel (run x U) e) :
    T=U ∧ d=e := by
  by_cases l : T≤U
  · rw [show U=T+(U-T) by omega,run_add] at g
    have a := singlePanel h g
    omega
  rw [show T=U+(T-U) by omega,run_add] at h
  have a := singlePanel g h
  omega

theorem uniquePlug (x y : Row) (r s : Int) (h : plug x r T=plug y s U) :
    T=U ∧ r=s := by
  have v := (fit x r T).1
  rw [h] at v
  have a := uniquePanel v (fit y s U).1
  unfold port at a
  omega

end Rule30.Copper
