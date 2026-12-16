import Rule30.DoubleRelayBobbinTrackRetryColumnClock

/-! The sampled output factors through a bounded one-column trace,
or through two such traces in uncalibrated mode. This locality result
holds on any two physical rows, independently of the launch proof. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
open Rotor.Front.Pair.Compass
open Queue (Panel)
set_option Elab.async false

theorem trigger_le (x : Row) (c : Int) (n : Nat) : trigger x c n≤n := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [trigger]
    split
    · omega
    exact Nat.add_le_add_right (ih _) _

theorem trigger_eq {x y : Row} {c : Int} {n : Nat}
    (h : ∀u,u≤n → run x u c=run y u c) : trigger x c n=trigger y c n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have f : x c=y c := h 0 (by omega)
    rw [trigger,trigger,f,ih]
    intro u l
    change run (run x 1) u c=run (run y 1) u c
    rw [←run_add,←run_add]
    exact h _ (by omega)

theorem sense_eq {x y : Row} {c : Int} {n : Nat}
    (h : ∀u,u≤n+2 → run x u c=run y u c) : sense x c n=sense y c n := by
  have l := trigger_le y c n
  rw [sense,sense,trigger_eq (n:=n) (fun u g => h u (by omega)),
    h _ (by omega),h _ (by omega)]

variable (q : Panel) (p : Plan) (j t cutoff : Nat)

def window (x y : Row) (c : Int) := ∀u,
  release q p j t cutoff+wait q p j≤u → u≤finish q p j t cutoff → run x u c=run y u c

theorem local_read {x y : Row}
    (h : window q p j t cutoff x y (port q (j+1)+↑(release q p j t cutoff)))
    (g : p.single=false → window q p j t cutoff x y (port q (j+2)+↑(release q p j t cutoff))) :
    issue q p j t cutoff x=issue q p j t cutoff y := by
  let T := release q p j t cutoff
  let a := wait q p j
  let d := reach q (j+1)
  let c := port q (j+1)+↑T
  let e := port q (j+2)+↑T
  let z := run x (T+a)
  let w := run y (T+a)
  have l : a≤d := Nat.min_le_right ..
  have m : q.distance (j+1)+1≤q.distance (j+2) := Coupler.Surge.length q (j+1) 1
  have b : 2*d≤q.distance (j+1) := by unfold d reach;omega
  have u (v : Nat) (r : a+v≤q.distance (j+2)+2) : run z v c=run w v c := by
    unfold z w
    rw [←run_add,←run_add]
    exact h _ (Nat.le_add_right ..) (by unfold finish T;omega)
  unfold issue
  dsimp only
  split
  next =>
    change decode q d j z c (trigger z c (d-a))=decode q d j w c (trigger w c (d-a))
    have f := trigger_le w c (d-a)
    rw [trigger_eq (n:=d-a) (fun i r => u i (by omega))]
    unfold decode compareAt lag
    rw [u _ (by omega),u _ (by omega)]
  next p0 =>
    have p1 : p.single=false := by simpa using p0
    have B : reach q (j+2)≤q.distance (j+2) := by unfold reach;omega
    have v (i : Nat) (r : i≤reach q (j+2)-a+2) : run z i e=run w i e := by
      unfold z w
      rw [←run_add,←run_add]
      exact g p1 _ (Nat.le_add_right ..) (by unfold finish T;omega)
    change recognize z c e (reach q (j+2)-a)=recognize w c e (reach q (j+2)-a)
    rw [recognize,recognize,sense_eq v,sense_eq (n:=reach q (j+2)-a)
      (fun i r => u i (by omega))]

end Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
