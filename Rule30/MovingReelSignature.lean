import Rule30.MovingReelDelay

/-! The same finite word at one fixed site covers every input,
delay and ordinary tick from initialization. It contains no wildcards.
An apparent match starting before station setup would force a
second defect inside eight turns known to be silent. -/
namespace Rule30.MovingReel

def signature (i : Fin 110256) := run bright (1103+i.val) (-948)
def reports (x : Row) (t : Nat) :=
  ∀ i : Fin 110256,run x (t+i.val) (-48520)=signature i

def startMark (n : Nat) := 103081+moment (release n)

theorem bright.first : watch bright 1103 := by
  apply (bright.live.sounded _).mpr
  exact ⟨0,rfl,by decide +kernel⟩

theorem bright.last : watch bright (1103+8*period) := by
  apply (bright.live.sounded _).mpr
  exact ⟨8,rfl,by decide +kernel⟩

theorem station.sensor (x : Row) (t : Nat) :
    run (station x) t (-948)=run x (103081+t) (-48520) := by
  unfold station
  rw [Recurrent.translate,←run_add];rfl

variable {x : Row} {t n : Nat} {s : Register}

theorem reports.begin (g : reports x t) (l : 103081≤t) :
    watch (station x) (t-103081) := by
  intro u m
  have e := g ⟨u,by omega⟩
  rw [station.sensor,show 103081+(t-103081+u)=t+u by omega]
  exact e.trans (bright.first u m)

theorem reports.endMark (g : reports x t) :
    watch (station x) (t+8*period-103081) := by
  intro u m
  have e := g ⟨8*period+u,by unfold period;omega⟩
  have a := bright.last u m
  rw [Nat.add_assoc] at a
  rw [station.sensor,show 103081+(t+8*period-103081+u)=t+(8*period+u) by unfold period;omega]
  exact e.trans a

theorem reports.exact (g : reports x t) (h : Station (station x) (delay n) 0 s) :
    t=startMark n ∧ s.answer=false := by
  obtain ⟨k,a,e⟩ := (h.sounded _).mp g.endMark
  obtain ⟨l,u,v⟩ := (snapshot.active _ _ _).mp e
  have b : 103081≤t := by unfold moment period release at *;omega
  obtain ⟨j,d,r⟩ := (h.sounded _).mp (g.begin b)
  obtain ⟨p,_,_⟩ := (snapshot.active _ _ _).mp r
  exact ⟨by unfold startMark moment period at *;omega,v⟩

theorem Station.mark (h : Station x (delay n) 0 s) (a : s.answer=false) :
    Station (run x (period*release n)) burst 0 (save false) := by
  have q := h.each (release n)
  rw [Nat.zero_add,snapshot.equal,snapshot,if_neg (by unfold release;omega),
    if_pos (Nat.le_refl _),a] at q
  rw [Station,delay.tail] at q
  exact q

theorem Station.reports (h : Station (station x) (delay n) 0 s) (a : s.answer=false) :
    MovingReel.reports x (startMark n) := by
  intro i
  have r := (h.mark a).trace bright.live (1103+i.val)
  rw [←run_add,station.sensor] at r
  rw [show startMark n+i.val=103081+(period*release n+(1103+i.val)) by
    unfold startMark moment;omega]
  exact r

theorem Station.alarm (h : Station (station x) (delay n) 0 s) (t : Nat) :
    MovingReel.reports x t ↔ t=startMark n ∧ s.answer=false := by
  constructor
  · exact fun g => g.exact h
  rintro ⟨rfl,a⟩
  exact h.reports a

theorem generated.alarm (a b c d e : Bool) (n t : Nat) :
    reports (generated a b c d e (delay n)) t ↔ t=startMark n ∧
      rule (rule a b c) (rule b c d) (rule c d e)=false :=
  (generated.station a b c d e (delay n)).alarm t

end Rule30.MovingReel
