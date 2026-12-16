import Rule30.DoubleRelayBobbinTrackTriple

/-! A live Track computation cannot contain a three-high progression
of common difference ten. Only the lower bound on the two successive
generation lengths is needed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Triple
open HiddenTile.Ivy.Fifo (Word)
open Weave (State Machine)
set_option Elab.async false

variable {P : Word} {s : State}

theorem future (h : ¬Weave.Stops (machine P).compile s) :
    ¬Weave.Stops (machine P).compile ((machine P).turn s) :=
  fun t => h ((shifted (machine P) s 1).mpr t)

theorem large (h : ¬Weave.Stops (machine P).compile s) : 2≤s.2.length := by
  rcases s with ⟨p,w⟩
  rw [Machine.terminal] at h
  match w with
  | [] => exact False.elim (h ⟨0,rfl⟩)
  | [b] =>
    exfalso
    cases p
    · exact h ⟨2,by rw [Machine.state,Machine.state,Machine.state,halve]
                    change ((machine P).turn (true,[b])).2=[]
                    rw [substitute];rfl⟩
    exact h ⟨1,by rw [Machine.state,Machine.state,substitute];rfl⟩
  | _::_::_ => simp

theorem wide (h : ¬Weave.Stops (machine P).compile s) :
    16≤(Weave.start (machine P).compile s).tape.length := by
  change 16≤(Weave.input s.2).length
  rw [Weave.length]
  have := large h
  omega

theorem middle_wide (hP : 0<P.length) (h : ¬Weave.Stops (machine P).compile s) :
    16≤(Weave.middle (Weave.stream (machine P).compile s)).length := by
  have a := large h
  have b := Timing.sweep_cost P s.2 s.1 hP
  rw [Weave.cost] at b
  change 8*s.2.length+(Weave.middle (Weave.stream (machine P).compile s)).length = _ at b
  omega

theorem sound (hP : 0<P.length) (j : Nat)
    (r : Triple (Weave.start (machine P).compile s) j) :
    Weave.Stops (machine P).compile s := by
  apply Classical.byContradiction
  intro h
  induction j using Nat.strongRecOn generalizing s with
  | ind j ih =>
    let c := (machine P).compile
    let y := Weave.pivot c s.1 (Weave.stream c s)
    have a : (Weave.start c s).tape.length=8*s.2.length := Weave.length _
    have b : 16≤y.tape.length := middle_wide hP h
    have d : 16≤8*s.2.length := a ▸ wide h
    by_cases t : j<8*s.2.length
    · have f : iterateSource CTS.next (Weave.start c s) (Weave.start c s).tape.length=y :=
        by rw [a];exact Weave.middleAt c s
      exact split (first s.2) (second (Weave.stream c s)) f b (a.symm ▸ t) r
    have u := future h
    have v := later (Weave.middleAt c s) (Nat.le_of_not_gt t) r
    have e : iterateSource CTS.next y y.tape.length =
        Weave.start c ((machine P).turn s) := by
      rw [Code.cycle]
      change Code.pass (Weave.pivot _ _ _) = _
      rw [Weave.second]
      exact congrArg (Weave.start c) ((machine P).exactly s)
    by_cases z : j-8*s.2.length<y.tape.length
    · exact split (second (Weave.stream c s)) (first _) e (wide u) z v
    exact ih _ (show j-8*s.2.length-y.tape.length<j by omega) (later e (by omega) v) u

end Rule30.DoubleRelay.Bobbin.Track.Triple
