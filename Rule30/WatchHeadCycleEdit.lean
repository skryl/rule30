import Rule30.WatchHeadCyclePulse

/-!
Each experiment changes just the specified site after recording the
ordinary row. The alarm theorem for the ordinary orbits uses none of
these interventions.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Cycle
open FirstMark (Input tape)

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

set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
set_option Elab.async false


theorem firstSender : ¬Watched.alarm.eventually (perturbed .i 305 362) :=
  changed (n:=15) (t:=5) (i:=361) (m:=520) (by decide) (by decide +kernel)

theorem firstOriginal : ¬Watched.alarm.eventually (perturbed .zi 3 60) :=
  changed (n:=0) (t:=3) (i:=59) (m:=1596) (by decide) (by decide +kernel)

theorem afterWrite : ¬Watched.alarm.eventually (perturbed .ii 2433 2490) :=
  changed (n:=121) (t:=13) (i:=2489) (m:=2669) (by decide) (by decide +kernel)

theorem gain : Watched.Control.First (perturbed .zz 3 60) 327 := by
  have v : count (finish true 31) 17 3 (word (load (tape .zz)) 3 ^^^ 2^59)=true := by
    decide +kernel
  obtain ⟨u,p,d⟩ := last (t:=3) (m:=17) (by decide) v
  rw [perturbed,prepared,start,(stage (charged _) 3 (by decide)).2,show (60:Int)=1+↑(59:Nat) by decide,rev]
  exact chain d (sealed p)

theorem staysQuiet : ¬Watched.alarm.eventually (perturbed .iz 2433 2490) :=
  changed (n:=121) (t:=13) (i:=2489) (m:=89) (by decide) (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Cycle
