import Rule30.CompassQueueFlareColumnTime
import Rule30.CompassQueueFlareCutLock

/-!
Follow the actual site-2 history on both kinds of diagnostic copy.
A single edit at the pin erases all later 00 on a marked trial and
creates 00 on a miss. Neither test needs to observe the edit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column
open Cut (lag pin delay PulseAt)
open Bell.Crest.Scan.Relay (Contact)
variable {x : Row} {b : Bool} {t : Nat}

theorem held (h : PulseAt x 9 b) (t : Nat) :
    run (Cut.cut x b) t 2=idle (offset 0 (lag b+t)) := by
  have a := Cut.sizes b
  by_cases l : t < delay b
  · rw [Cut.baseRun (Cut.west (Cut.contact h) b) t 2
      (by unfold Cut.total at a;unfold pin;omega),idle]
    exact same (by unfold offset site pin;omega)
  have g := (Cut.lock h).keep (by unfold Cut.phaseAt;omega) (t-delay b)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at g
  rw [g.1 _ (by decide),idle]
  unfold Cut.total at a
  exact same (by unfold Cut.phaseAt Cut.total offset site;omega)

theorem veto (h : PulseAt x 9 b) : ¬detects (Cut.cut x b) := by
  rintro ⟨t,l,r⟩
  rw [held h t] at l
  rw [held h (t+1),← Nat.add_assoc,show offset 0 (lag b+t+1)=
    offset 0 (lag b+t)+39 by unfold offset;omega] at r
  rcases uninterrupted (z:=offset 0 (lag b+t)) (by unfold offset site;omega) with v|v
  · exact Bool.false_ne_true (l.symm.trans v)
  exact Bool.false_ne_true (r.symm.trans v)

theorem force (h : Contact x true) (b : Bool) :
    initialPair (Cut.cut x b) (16-lag b) := by
  have a := Cut.extent b
  have w := Cut.forcedWave h b
  refine ⟨⟨contact (w.run _) (.inl (by unfold flightTime;omega)),
    contact (w.run _) (.inr (by unfold flightTime;omega))⟩,?_⟩
  rintro t l ⟨p,q⟩
  rw [incoming (w.run t) (by unfold flightTime;omega)] at p
  by_cases u : t+1=16-lag b
  · rw [idle,same (j:=40+39*15) (by unfold offset site;omega)] at p
    revert p;decide
  rw [incoming (w.run (t+1)) (by unfold flightTime;omega),← Nat.add_assoc,
      show offset 0 (lag b+t+1)=offset 0 (lag b+t)+39 by unfold offset;omega] at q
  rcases uninterrupted (z:=offset 0 (lag b+t)) (by unfold offset site;omega) with v|v
  · exact Bool.false_ne_true (p.symm.trans v)
  exact Bool.false_ne_true (q.symm.trans v)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column
