import Rule30.DoubleRelayBobbinTrackFlareEchoRecord
import Rule30.DoubleRelayBobbinTrackFlareEchoReel
import Rule30.FlareMountPartial

/-! The sound alarm on the original Mount orbit becomes a repeated
report, with the same exact restriction on the lengths actually written. -/
namespace Rule30.DoubleRelay.Bobbin.Track.FlareEcho
open Rotor.Front.Pair.Compass.Queue.Flare
open CTS (Program initial next halted)
set_option Elab.async false

theorem mounted (p q : Program) (w : Forest.Word) :
    Armed (Forest.Mount.board p q w) (site 0) := by
  apply armed
  intro i h
  have l := Forest.Mount.before p q w.length
  rw [Forest.Mount.lower _ _ _ _ (by omega),
    Forest.off (by intro j u;have := Forest.between q u;omega),
    Forest.field,if_pos (by unfold Forest.last Mill.point Mill.base;omega),
    Intercept.board,if_neg (by unfold Mill.point Mill.base;omega)]

theorem forest (p q : Program) (w : Forest.Word) :
    Verdict (run ((Forest.Mount.code p q).row w)) (!Forest.persistent q w)
      (Forest.Mount.date p q w) := by
  rw [Forest.Mount.encoded]
  constructor
  · intro b
    exact record (mounted p q w) (Forest.Mount.station p (by simpa using b)).alarm
  intro b
  exact silent (mounted p q w) (Forest.Mount.hush p (by simpa using b)).2

/-- Even a single positive report certifies exhaustion. The same
verdict can be read after missing any finite initial history. -/
theorem partialAlarm (p : Program) (w : Forest.Word) :
    let x := (Forest.Mount.patched p).row w
    let target := Halts next halted (initial p w) ∧ Forest.Mount.Clean p w
    ((∃t,alarm (run x t)) ↔ target) ∧ (recurring x ↔ target) := by
  have d := (forest p (Forest.Mount.proxy p) w).exact
  simp only [Bool.not_eq_true',Forest.Mount.verdict] at d
  exact d

theorem aligned {p : Program} (a : Forest.Aligned p) (w : Forest.Word) :
    recurring ((Forest.Mount.code p p).row w) ↔ Halts next halted (initial p w) := by
  rw [Forest.classification a]
  simpa only [recurring,Bool.not_eq_true'] using (forest p p w).exact.2

theorem during {p : Program} {w : Forest.Word} {j : Nat} (h : Forest.Mount.visit p w j)
    {t : Nat} (l : t≤Forest.Mount.time p w j) :
    clear (run ((Forest.Mount.patched p).row w) t) := by
  let x := (Forest.Mount.patched p).row w
  have a : Armed x (site 0) := by
    rw [show x=(Forest.Mount.code p (Forest.Mount.proxy p)).row w by rfl,Forest.Mount.encoded]
    exact mounted _ _ _
  apply Classical.byContradiction
  intro g
  obtain ⟨k,z⟩ := earliest (a.detector.mp ((result a).2.1.mp ⟨t,g⟩))
  have e := a.report z
  by_cases u : t<11*k+flightTime 0
  · exact g (before a e u)
  exact ((Forest.Mount.every h).2 _ (by omega)).2 ((Prefix.fires _).mpr e.1)

end Rule30.DoubleRelay.Bobbin.Track.FlareEcho
