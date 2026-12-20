import Rule30.TrackSpoolQuotientTapCheck

/-! The four early and four late arrival cases of the causal port. -/
namespace Rule30.TrackSpool.Quotient.Tap
open LampStop.Octave (Lane Edge)
open Grid.Revisit.PhaseCounter
open HiddenTile (Strip)
open HiddenTile.Fir (view)
open HiddenFollow.Phase (cleared)
open Ruler (frame)
open Packet (Has evolve)
set_option maxHeartbeats 2000000

variable {x : Row} {j : Int} {i : S} {b u : Bool}

private theorem shrink {p n k : Nat} (h : Wheel.steady .second p n=true)
    (r : k≤n) : Wheel.steady .second p k=true := by
  induction n with
  | zero => rwa [show k=0 by omega]
  | succ n ih =>
    by_cases l : k=n+1
    · rwa [l]
    rw [Wheel.steady,Bool.and_eq_true] at h
    exact ih h.1 (by omega)

theorem read (a : Edge x j .a i) (v : Strip x (j-1194) 1194 (prep b)) :
    Strip (run x 63) (j-1131) (width b i) (pivot b i) := by
  let n := Lane.a.offset i
  let s := Lane.a.state i
  have d := seen b i
  simp only [before,Bool.and_eq_true] at d
  by_cases l : n≤63
  · rw [if_pos l] at d
    have w := (Wheel.layers (shrink (steady b) l) a.1 v).1
    have f : Has (view (frame x n) (j-1194)) 0 1194
        (Wheel.layer .second (prep b) n) := by
      intro k h
      rw [view,Int.zero_add]
      exact (w k h).symm
    have g : Has (view (frame x n) (j-1194)) (0+↑(1194:Nat)) s.width s.code := by
      intro k h
      rw [view,show j-1194+(0+↑(1194:Nat)+↑k)=j+↑k by omega]
      exact (a.2.1 k h).symm
    have z := ((TagRelay.Sixteen.Ending.begin (f.append g)).advance d.1).1
    rw [HiddenFollow.Phase.Tap.plane,←Ruler.add,show n+(63-Lane.a.offset i)=63 by
      unfold n at *;omega] at z
    intro k h
    have e := z k h
    rw [view,frame,show j-1194+(0+↑k)+↑(63:Nat)=j-1131+↑k by omega] at e
    exact e.symm
  rw [if_neg l,decide_eq_true_eq] at d
  have w := (Wheel.layers (steady b) (fun t r => a.1 t (by unfold n at l;omega)) v).1
  rw [d.1.1,d.1.2]
  intro k h
  have e := w k h
  rw [frame,show j-1194+↑k+↑(63:Nat)=j-1131+↑k by omega] at e
  exact e

theorem visible (h : Strip x (j-1131) (width b i) (pivot b i)) :
    x (j-4)=(b && decide (i=0)) := by
  have d := seen b i
  simp only [before,Bool.and_eq_true,decide_eq_true_eq] at d
  rw [show j-4=j-1131+↑(1127:Nat) by omega,h _ d.2.1,d.2.2]

theorem write (h : Strip x (j-1131) (width true (start u)) (pivot true (start u))) :
    Strip (Wheel.Edit.flip x (j-4)) (j-1131) (width true (start u))
      (edited u (pivot true (start u))) := by
  rw [Wheel.Edit.flip,visible h,
    (by decide : ∀u,(true && decide (start u=0))=u) u,
    show j-4=j-1131+↑(1127:Nat) by omega]
  exact HiddenTile.Cascade.edit h _ _

theorem onward (h : Strip x j (width true (start u)) (edited u (pivot true (start u)))) :
    HiddenFollow.Phase.Bridge.Arrival x j 80 (Lane.g.state (target u)) (elapsed u) := by
  have f : Has (view x j) 0 (width true (start u)) (edited u (pivot true (start u))) := by
    intro k h'
    rw [view,Int.zero_add]
    exact (h k h').symm
  have g := flipped u
  simp only [after,Bool.and_eq_true] at g
  obtain ⟨a,d⟩ := (TagRelay.Sixteen.Ending.begin f).advance g.2
  rw [HiddenFollow.Phase.Tap.plane] at a
  refine ⟨?_,?_,(by decide : ∀u,(80+elapsed u)%34=(Lane.g.state (target u)).phase%34) u⟩
  · intro k l
    refine ⟨evolve (edited u (pivot true (start u))) k,?_,cleared g.1 l⟩
    intro r h'
    have w := d k l r h'
    rw [HiddenFollow.Phase.Tap.plane] at w
    exact w
  intro r h'
  have w := a r h'
  rw [Int.zero_add] at w
  exact w.symm

end Rule30.TrackSpool.Quotient.Tap
