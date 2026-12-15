import Rule30.DoubleRelayReturnRead

/-!
The same detector-independent reader also recovers the full
transfer configuration after any redistribution in the live gap.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return
open Ruler
open Contact (distance)

variable {x u : Row} {k m r y q p c : Nat}

private theorem locateEq (e : ∀ j≥ -36, x j=u j) (m : Nat) :
    Drift.locate x m=Drift.locate u m := by
  have a : Drift.passed x=Drift.passed u := by
    funext n
    apply Bool.eq_iff_iff.mpr
    simp only [Drift.passed,decide_eq_true_eq]
    constructor
    · intro s i
      rw [←e _ (by unfold Drift.point;omega)]
      exact s i
    intro s i
    rw [e _ (by unfold Drift.point;omega)]
    exact s i
  rw [Drift.locate,Drift.locate,a]

private theorem rightEq (e : ∀ j≥ -36, x j=u j) (m q : Nat) :
    distance (Drift.center x q) m=distance (Drift.center u q) m ∧
    distance (Drift.shifted x q) m=distance (Drift.shifted u q) m := by
  constructor <;> unfold distance <;> apply congrArg (fun f => Odometer.first f m) <;>
    funext i <;> exact e _ (by omega)

theorem Ride.observations (h : Ride x r q c) (p : Nat) (a : p≤2) (b : lag r q c≤m) :
    reach (run x p) m=lag r q c-p ∧ Drift.locate (run x p) m=q ∧
    ∃ u, Drift.Flow u r q ∧ ∀ j≥ -36, run x p j=run u p j := by
  obtain ⟨u,g,d⟩ := h
  have z := d.after p
  rw [show -(lag r q c:Int)+p= -↑(lag r q c-p:Nat) by unfold lag;omega] at z
  have e (j : Int) (hj : -36≤j) : run x p j=run u p j := z.2 _ (by unfold lag;omega)
  have v (j : Int) (hj : j≤ -36) : run u p j=Balance.ink j := by
    rw [g.same _ a _ (by omega),Drift.west _ _ (by omega)]
  rw [locateEq e,g.locate _ a (by unfold lag at b;omega)]
  exact ⟨distanceAt z v (by unfold lag;omega) (by omega),rfl,u,g,e⟩

theorem Ride.read (h : Ride x r q c) (k : Nat) (b : lag r q c≤m) :
    inspect x k m=if q=0 then start r 0 else test r q c := by
  obtain ⟨a,w,u,g,e⟩ := h.observations 0 (by omega) b
  change reach x m=lag r q c at a
  change Drift.locate x m=q at w
  change ∀ j≥ -36, x j=u j at e
  have v : distance (Drift.center x q) m=512*r :=
    (rightEq e m q).1.trans (g.right (by unfold lag at b;omega))
  simp only [inspect,a,w,v,show lag r q c≠36 by unfold lag;omega,
    show lag r q c%256=64 by unfold lag;omega,show 512*r/512=r by omega,
    show (lag r q c-64-256*q)/512-r=c by unfold lag;omega]
  simp

theorem Ride.bump (h : Ride x (r+1) q c) (k : Nat) (b : lag (r+1) q c≤m) :
    inspect (run x 2) k m=Return.bump r q c := by
  obtain ⟨a,w,u,g,e⟩ := h.observations 2 (by omega) b
  have v : distance (Drift.shifted (run x 2) q) m=512*r+508 :=
    (rightEq e m q).2.trans (g.shifted (by unfold lag at b;omega))
  simp only [inspect,a,w,v,show lag (r+1) q c-2≠36 by unfold lag;omega,
    show (lag (r+1) q c-2)%256=62 by unfold lag;omega,
    show (512*r+508)/512=r by omega,
    show (lag (r+1) q c-2-62-256*q)/512-r-1=c by unfold lag;omega]
  simp

theorem Open.read (h : Open x k r y) (a : 64+512*r≤m) (b : 512*y+1≤m) :
    inspect x k m=start r y ∧ inspect (run x 1) k m=branch r y := by
  cases y with
  | succ y => exact ⟨h.positive (by omega) b 0 (by omega),h.positive (by omega) b 1 (by omega)⟩
  | zero =>
    refine ⟨h.switch.read k (by unfold lag;omega),?_⟩
    have v := (h.switch.observations 1 (by decide) (by unfold lag;omega : lag r 0 0≤m)).1
    simp only [inspect,v,show lag r 0 0-1≠36 by unfold lag;omega,
      show (lag r 0 0-1)%256=63 by unfold lag;omega,show (lag r 0 0-1-63)/512=r by unfold lag;omega]
    simp

theorem observed (k r y i m : Nat) (ok : r≤k) (a : i≤r) (b : i≤y)
    (u : 64+512*r≤m) (v : 512*y+1≤m) :
    inspect (run (seed k r y) (512*i)) k m=start (r-i) (y-i) ∧
    inspect (run (seed k r y) (512*i+1)) k m=branch (r-i) (y-i) := by
  rw [run_add]
  exact ((setup k r y ok).many i a b).read (by omega) (by omega)

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return
