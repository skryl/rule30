import Rule30.DoubleRelayReturnInput

/-!
The last loop uses one fixed physical zero-test site. Its signal
can be observed one tick later and propagates on the final branch
all the way to the detector. Inserting an earlier mark gives a
shorter legal countdown with a different first report date.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return
open Drift (charge)

variable {x : Row} {p s m : Nat}

theorem Down.flag (h : Down x p) :
    x (-48)=decide (charge p≠0) ∧ run x 1 (-47)=decide (charge p=0) := by
  obtain ⟨u,g,d⟩ := h
  have a : x (-48)=decide (charge p≠0) := by
    cases p with
    | zero =>
      have e : x (-48)≠u (-48) := d.1
      rw [g _ (by decide)] at e
      cases v : x (-48)
      · rfl
      exact False.elim (e v)
    | succ p =>
      rw [d.2 _ (by unfold gap;omega),g _ (by decide),
        decide_eq_true (by unfold charge;omega : charge (p+1)≠0)]
      rfl
  refine ⟨a,?_⟩
  change localRule (x (-48)) (x (-47)) (x (-46))=_
  rw [a,d.2 _ (by unfold gap;omega),d.2 _ (by unfold gap;omega),
      g _ (by decide),g _ (by decide)]
  by_cases b : charge p=0
  · rw [decide_eq_true b,decide_eq_false (by omega)]
    rfl
  rw [decide_eq_true b,decide_eq_false b]
  rfl

theorem Down.shorten (h : Down x p) (lt : s<p) :
    Down (Recurrent.toggle x (-(gap s:Int))) s := by
  obtain ⟨u,g,d⟩ := h
  refine ⟨u,g,?_,?_⟩
  · rw [Recurrent.toggle,if_pos rfl,d.2 _ (by unfold gap;omega)]
    cases u (-(gap s:Int)) <;> decide
  intro j hj
  rw [Recurrent.toggle,if_neg (by omega),d.2 _ (by unfold gap at *;omega)]

theorem Down.reroute (h : Down x p) (lt : s<p) (k : Nat) (b : gap p≤m) :
    let z := Recurrent.toggle x (-(gap s:Int))
    (∀ j, z j≠x j ↔ j= -(gap s:Int)) ∧
    First x (gap p+9) ∧ First z (gap s+9) ∧
    gap s+9<gap p+9 ∧
    ∀ i≤charge s, sim.Rel (drain (charge s-i)) (run z (wait s i)) ∧
      inspect (run z (wait s i)) k m=drain (charge s-i) := by
  have g := h.shorten lt
  exact ⟨Recurrent.toggle_one x _,h.report,g.report,by unfold gap;omega,
      fun i hi => g.live k i hi (by unfold gap at *;omega)⟩

theorem Down.intervene (h : Down x p) (pos : 0<charge p) :
    let z := Recurrent.toggle x (-48)
    x (-48)=true ∧ z (-48)=false ∧
    run x 1 (-47)=false ∧ run z 1 (-47)=true ∧
    sim.Rel (drain 0) z ∧ First z 57 ∧ First x (57+256*p) := by
  have g : Down (Recurrent.toggle x (-48)) 0 := h.shorten (by unfold charge at pos;omega)
  have a := h.flag
  rw [decide_eq_true (by omega : charge p≠0),decide_eq_false (by omega : ¬charge p=0)] at a
  rw [show 57+256*p=gap p+9 by unfold gap;omega]
  exact ⟨a.1,g.flag.1,a.2,g.flag.2,Accepted.drain g,g.report,h.report⟩

theorem flags (k r y i : Nat) (a : r≤k) (ok : y<r) (u : i≤charge (r-y)) :
    let z := run (seed k r y) (512*y+Drift.span (r-y)+16+wait (r-y) i)
    z (-48)=decide (i≠charge (r-y)) ∧ run z 1 (-47)=decide (i=charge (r-y)) := by
  have h := live k r y (r-y) a (by omega)
  rw [Nat.sub_self] at h
  have g := h.release
  rw [show r-y+2*0=r-y by omega] at g
  have p := (g.after (min (2*i) (r-y)) (by omega)).flag
  rw [show charge (r-y-min (2*i) (r-y))=charge (r-y)-i by unfold charge at *;omega] at p
  dsimp only
  rw [run_add,run_add _ (512*y+Drift.span (r-y)),wait,p.1,p.2]
  simp [show charge (r-y)-i=0 ↔ i=charge (r-y) by omega]

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return
