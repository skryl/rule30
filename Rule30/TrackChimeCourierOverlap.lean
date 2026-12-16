import Rule30.TrackChimeCourierPort
import Rule30.TrackChimeTrioWatch

/-! Exact scope of a moving relay. Its full preparation may end in
a stationary receiver but cannot cross an already active Trio receiver
on the same contact dates. Even a single site disagrees one hop out. -/
namespace Rule30.TrackChime.Courier
open HiddenTile.Fir (view)
open TagRelay
set_option Elab.async false
set_option maxHeartbeats 900000

variable {x y : Row} {b : Bool} {d m k : Nat}

theorem here (g : Trio.Armed x d) (m : Nat) :
    run x (date m) 155=false := by
  have e := Gate.arrival (Trio.loaded g m) (-5) (by decide)
  rw [←sampled,receive,view,show (160:Int)+(-5)=155 by rfl] at e
  rw [e,Gate.target,Direct.install,if_neg (by decide)]
  decide +kernel

theorem nextDoor (g : Port (source x (date m) 1) (load 391 y) b) :
    run x (date m) 155=true := by
  have e := g.1 (-6) (by decide)
  rw [source,view,show (160:Int)+↑(1:Nat)+(-6)=155 by rfl] at e
  rw [e,load,supplyRow,Gate.target,Direct.install,if_neg (by decide)]
  decide +kernel

theorem lined (x : Row) (m k : Nat) :
    trip 391 (source x (date m) (k+1)) k=
      source x (date (m+70*k)) 1 := by
  funext j
  rw [trip,source,HiddenTile.Fir.view_run,←run_add,view,view,source,view,
    (samePhase m k).1,slow]
  congr 1;omega

theorem finiteConflict (g : Trio.Armed x d) :
    ¬Port (source x (date m) (k+1)) (prepare 391 (k+1) y) b := by
  intro e
  have a (r : Nat) : prepare 391 (r+1) y=prepare 391 r (load 391 y) := by
    induction r with
    | zero => rfl
    | succ r ih => exact congrArg (load 391) ih
  rw [a] at e
  have h := ship e
  rw [lined] at h
  exact Bool.false_ne_true ((here g _).symm.trans (nextDoor h))

theorem conflict (g : Trio.Armed x d) :
    ¬Port (source x (date m) (k+1)) (control 391) b := by
  intro e
  have h := travel e k
  rw [lined] at h
  have t := nextDoor (x:=x) (m:=m+70*k) (y:=control 391) (b:=b)
    ⟨h.1.trans (installed 391),h.2⟩
  exact Bool.false_ne_true ((here g _).symm.trans t)

end Rule30.TrackChime.Courier
