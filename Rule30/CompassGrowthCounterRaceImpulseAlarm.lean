import Rule30.CompassGrowthCounterRaceImpulseWave

/-!
The west timer is silent in isolation. It also blocks a
late wave forever. An early wave reaches 0011 before the
timer can affect a detector site. Erasure at the launching
test leaves precisely the isolated timer.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
open Stop (detector)
open Queue.Flare (lit)

variable {l : Layout} {t : Nat}

private theorem quietEther (t : Nat) : ¬lit (run ether t) := by
  have g : Queue.Flare.Base (run ether t) 2 (14+39*↑t) := by
    intro i _
    rw [periodic];congr 1;omega
  exact g.quiet (by decide) (by omega)

theorem isolated (x : Nat) : ¬detector.eventually (lower x) := by
  rintro ⟨t,g⟩
  by_cases h : change x≤t
  · apply high.quiet
    refine ⟨t-change x,?_⟩
    rwa [←(under x).1,←run_add,Nat.add_sub_of_le h]
  rw [Stop.fires] at g
  by_cases e : t+14≤change x
  · have f (i : Int) (a : -2≤i) : run (lower x) t i=run ether t i :=
      (under x).2 _ (by omega) _ (by unfold right;omega)
    rw [lit,f _ (by decide),f _ (by decide),f _ (by decide),f _ (by decide)] at g
    exact quietEther _ g
  exact dark x (t:=t) (d:=change x-t) (by omega) (by omega) g

theorem Valid.veto (a : Valid l) : ¬detector.eventually l.erased := by
  rw [a.cancel.2.1]
  exact March.later (isolated _) _

theorem Valid.early (a : Valid l) (u : t+14≤l.close) :
    detector.fires (l.row t) ↔ detector.fires (l.frame t) := by
  unfold Layout.close at u
  have g (i : Int) (p : -2≤i) := a.above t (i:=i) (by unfold Layout.low right;omega)
  rw [Stop.fires,Stop.fires,Layout.frame,lit,lit,
    g _ (by decide),g _ (by decide),g _ (by decide),g _ (by decide)]

theorem Valid.wait (a : Valid l) (u : t≤l.day) : ¬detector.fires (l.row t) := by
  have g (i : Int) (p : i≤17) := a.until u (i:=i) p
  rw [Stop.fires,lit,g _ (by decide),g _ (by decide),g _ (by decide),g _ (by decide)]
  exact fun h => isolated (3*l.timer) ⟨t,(Stop.fires _).mpr h⟩

theorem Valid.first (a : Valid l) (h : l.length≤l.timer) :
    detector.fires (l.row l.alarm) ∧ ∀t<l.alarm,¬detector.fires (l.row t) := by
  have p : l.alarm+14≤l.close := by unfold Layout.alarm Layout.close Rebound.limit change;omega
  have u := a.bounds.2.2
  have w := (a.flight (Nat.le_of_lt u)).alarm (t:=l.alarm) (Nat.le_refl _)
  rw [show Rebound.limit l.length-l.alarm=0 by unfold Layout.alarm;omega,run] at w
  refine ⟨(a.early p).mpr w.1,?_⟩
  intro t e
  by_cases r : t≤l.day
  · exact a.wait r
  exact fun g => (a.flight (by omega : l.day≤t)).silent e ((a.early (by omega)).mp g)

theorem Valid.under (a : Valid l) (h : l.timer<l.length) (e : t≤l.close)
    {i : Int} (p : i≤17) : l.row t i=run l.west t i := by
  unfold Layout.close at e
  induction t generalizing i with
  | zero => exact a.until (Nat.zero_le _) p
  | succ t ih =>
    by_cases w : t+1≤l.day
    · exact a.until w p
    by_cases u : l.low+↑(t+1:Nat)<i
    · rw [a.above _ u,Layout.west,(Race.under _).2 _ e _ u,
        a.clear (by omega : l.day≤t+1) (by unfold change at e;omega)]
    have s : i≤11 := by unfold Layout.low right at u;omega
    change step (l.row t) i=step (run l.west t) i
    rw [step,step,ih (by omega) (by omega),ih (by omega) (by omega),ih (by omega) (by omega)]

theorem Valid.quiet (a : Valid l) (h : l.timer<l.length) :
    ¬detector.eventually l.initial := by
  rintro ⟨t,g⟩
  by_cases p : t≤l.close
  · change detector.fires (l.row t) at g
    have f (i : Int) (q : i≤17) := a.under h p (i:=i) q
    rw [Stop.fires,lit,f _ (by decide),f _ (by decide),f _ (by decide),f _ (by decide)] at g
    exact isolated (3*l.timer) ⟨t,(Stop.fires _).mpr g⟩
  have e (i : Int) (q : i≤13) : l.row l.close i=stopRow i := by
    rw [a.under h (Nat.le_refl _) (by omega)]
    exact congrFun (Race.under (3*l.timer)).1 i
  have r : Beacon.Armed (l.row l.close) 0 := by
    refine ⟨Stop.Wave.below high.live (fun i u => e _ (by change i<13 at u;omega)),?_⟩
    rw [e _ (by decide)];exact high.held
  exact r.quiet ⟨t-l.close,by rwa [Layout.later,Nat.add_sub_of_le (by omega)]⟩

theorem Valid.answer (a : Valid l) : detector.eventually l.initial ↔ l.length≤l.timer :=
  ⟨fun _ => Nat.le_of_not_gt (fun h => a.quiet h ‹_›),fun h => ⟨_,(a.first h).1⟩⟩

theorem Valid.safe (a : Valid l) (u : t<l.alarm) : ¬detector.fires (l.row t) := by
  by_cases l : l.length≤l.timer
  · exact (a.first l).2 _ u
  exact fun g => a.quiet (by omega) ⟨t,g⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
