import Rule30.HiddenTileIvyBudApproach

/-! During storage the walker returns to an identical western
continuation every 39 ticks. No dormant phase can alter the
observer during one such interval, however many are used. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Willow (Slot)
open Routing.Op (LeftEq)
open Fir (view)

variable {x y : Row} {i a : Slot} {r s : Nat → Row} {t u n : Nat}

theorem Travel.common (g : Travel r i n y) (l : u<n+2) :
    LeftEq (checkpoint r n u) (stages (n+1-u) y) := by
  cases u with
  | zero => exact g.start.base
  | succ u =>
    rw [show n+1-(u+1)=n-u by omega]
    exact (g.stored (u:=u) (by omega)).base

theorem Travel.late (g : Travel r i n y) (h : Travel s a n y)
    (l : stamp n≤t) (p : t<length n) : r t probe=s t probe := by
  let u := (t-stamp n)/39
  have z : u<n+2 ∧ moment n u≤t ∧ t<moment n u+39 := by
    unfold u moment
    unfold stamp length at *
    omega
  have e := (g.common z.1).trans (h.common z.1).symm
  rw [show t=moment n u+(t-moment n u) by omega,g.later _ (by unfold moment stamp;omega),
    h.later _ (by unfold moment stamp;omega)]
  apply light_cone
  intro j _ b
  have q := e (j-position n u) (by unfold position probe at *;omega)
  rwa [checkpoint,checkpoint,view,view,show position n u+(j-position n u)=j by omega] at q

theorem Travel.diff (g : Travel r i n y) (h : Travel s a n y) (l : t<length n) :
    r t probe≠s t probe ↔ differs i a t := by
  rcases Nat.lt_or_ge t (stamp n) with p|p
  · exact g.toReset h p
  exact iff_of_false (fun q => q (g.late h p l)) (by unfold differs stamp at *;omega)

theorem Travel.sensor (g : Travel r i n y) (t : Nat) (l : t≤horizon) :
    r (gate+t) probe=wave i t :=
  (g.exit t).trans (response g.fly.launch.free l)

theorem Ready.column (g : Ready x n i) (k : Nat) :
    run x (length n*k+24483) 0=Bud.child x n k := by
  have h := (Running.atTurn g k).travel.sensor 31 (by decide)
  rw [orbit,←run_add,trace,wave.signal] at h
  rw [g.child]
  exact h

theorem Ready.compare (g : Ready x n i) (h : Ready y n a) (q k : Nat) (l : t<length n) :
    run x (length n*q+t) 0≠run y (length n*k+t) 0 ↔ differs (state i q) (state a k) t := by
  have v := (Running.atTurn g q).travel.diff (Running.atTurn h k).travel l
  rwa [orbit,orbit,←run_add,←run_add,trace,trace] at v

end Rule30.HiddenTile.Ivy.Bud
