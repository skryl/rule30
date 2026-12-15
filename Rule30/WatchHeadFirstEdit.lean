import Rule30.WatchHeadFirstPulse

/-!
Each experiment changes just the specified site after recording the
ordinary row. The alarm theorem for the ordinary orbits uses none of
these interventions.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.FirstMark

def perturbed (k : Input) (t : Nat) (j : Int) :=
  flip (run (encode.row (tape k)) t) j

private def test (i t m y : Nat) :=
  count (finish false m) (20-t) t (word y t ^^^ 2^i)

private theorem changed {n i t m : Nat} {k : Input} (ht : t<20)
    (h : inspect n (test i t m) (load (tape k))=true) :
    ¬Watched.alarm.eventually (perturbed k (20*n+t) (1+↑i)) := by
  rw [inspect_eq] at h
  obtain ⟨z,a,e,g,_⟩ := through (charged _) h false
  obtain ⟨u,p,d⟩ := last (t:=t) (m:=20-t) (by omega) e
  rw [perturbed,prepared,start,run_add,g,(stage a t ht).2,rev]
  exact mt d.eventual.mp (sealed p)

set_option maxRecDepth 5000
set_option maxHeartbeats 6000000
set_option Elab.async false

theorem firstSender : ¬Watched.alarm.eventually (perturbed .i 196 249) :=
  changed (n:=9) (t:=16) (i:=248) (m:=251) (by decide) (by decide +kernel)

theorem survivor : ¬Watched.alarm.eventually (perturbed .iz 1540 1586) :=
  changed (n:=77) (t:=0) (i:=1585) (m:=734) (by decide) (by decide +kernel)

theorem original : ¬Watched.alarm.eventually (perturbed .zi 12 65) :=
  changed (n:=0) (t:=12) (i:=64) (m:=836) (by decide) (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.FirstMark
