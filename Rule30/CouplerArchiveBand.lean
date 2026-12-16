import Rule30.CouplerArchivePickup

/-! At every command boundary, including all five load commands,
the unused KEEP field is exactly the same western half-row. -/
namespace Rule30.Coupler.Archive.Pickup
open Center.Reverse (word short)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option Elab.async false

variable {x : Row} {i j : Int} {m n k r s t u v w : Nat} {a b c : Bool}

def Belt (x : Row) (a b c : Bool) :=
  Drive.West x Triple.loop ∧ Echo.Has x (Triple.record a b c)

theorem command (h : Drive.West x Triple.loop) :
    Echo.West x (Echo.field Cache.keep (Drive.field Triple.loop)) := by
  rw [←show Drive.field Triple.loop=Echo.field Cache.keep (Drive.field Triple.loop)
    from Triple.fixed 1]
  exact h

theorem turn (h : Belt x a b c) : Belt (station x 1) (!a) b (c ^^ b) :=
  Triple.pass a b c (command h.1) h.2

theorem prior {u y : Echo.Segment} {ws : List (Nat × Echo.Segment)}
    (h : Echo.valid u y (Triple.passes m) ws=true)
    (e : Drive.West x Triple.loop) (f : Echo.Has x u) (l : k≤m) :
    Drive.West (station x k) Triple.loop := by
  induction k generalizing x u m ws with
  | zero =>
    rw [show station x 0=x by funext j;simp [station,view,position,run]]
    exact e
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases ws with
      | nil => contradiction
      | cons z ws =>
        rcases z with ⟨mask,w⟩
        rw [Triple.passes,List.replicate_succ,Echo.valid,Bool.and_eq_true,Bool.and_eq_true] at h
        have q := Echo.applyStep (command e) (show word x 0 u.width=u.value from f)
          (of_decide_eq_true h.1.1) h.1.2
        rw [Nat.add_comm k,←Echo.compose]
        exact ih h.2 q.1 q.2 (by omega)

set_option maxHeartbeats 6500000 in
theorem loadCheck (a b c : Bool) :
    Echo.valid (Triple.source a b c) (Triple.record a b c) (Triple.passes 5)
      (Triple.loadLog a b c)=true := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem western (e : Ready x a b c) (k : Nat) : Drive.West (station x k) Triple.loop := by
  by_cases h : k≤5
  · exact prior (loadCheck a b c) e.1 e.2 h
  let n := (k-5)/2
  have z : Belt (frame x n) a b c := alive e n
  by_cases d : k=5+2*n
  · rw [d];exact z.1
  have q := (turn z).1
  unfold frame at q
  rw [Echo.compose,show 5+2*n+1=k by unfold n at *;omega] at q
  exact q

theorem travels (h : Drive.West x Triple.loop)
    (f : Drive.West (station x 1) Triple.loop) (l : i+t<0) :
    run x (t+26) (i-13)=run x t i := by
  have z : run (station x 1) t i=run x t i := by
    apply light_cone
    intro j _ m
    rw [f _ (by omega),h _ (by omega)]
  rw [station,view_run,view,←run_add,show 26*1+t=t+26 by omega,
    show position 1+i=i-13 by unfold position;omega] at z
  exact z

theorem far (e : Ready x a b c) (k : Nat) (l : i+↑t+48<0) :
    Western (run (station x k) t) i := by
  have q := western e k
  have f : Drive.West (station (station x k) 1) Triple.loop := by
    rw [Echo.compose];exact western e _
  intro u m
  rw [←run_add,←run_add,show t+(u+26)=t+u+26 by omega]
  exact ⟨travels q f (by omega),by
    rw [show i-12=i+1-13 by omega]
    exact travels q f (by omega)⟩

end Rule30.Coupler.Archive.Pickup
