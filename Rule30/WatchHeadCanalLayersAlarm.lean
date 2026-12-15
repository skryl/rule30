import Rule30.WatchHeadCanalLayersTime

/-! One fixed table and one encoder cover arbitrarily late
first reporting generations, retaining every actual command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Parity.Layers
open Compass.Pulse (Word)
variable (n d : Nat) (w : Word)

theorem now :
    let v := stack d (tape w)
    goal.marked (iterateSource CTS.next (initial v) (count v)) ↔ parity w=true := by
  dsimp only
  rw [(history d w).1,←result]
  exact Parity.now w

theorem source : marked (stack d (tape w)) ↔ parity w=true := by
  have g := peel d (tape w)
  constructor
  · rintro ⟨i,e⟩
    have q : 4*weight d (tape w)≤i := Nat.le_of_not_lt fun b => g.2.1 i b e
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le q
    rw [Scan.add,g.1] at e
    exact (Parity.source w).mp ⟨k,e⟩
  exact fun h => ⟨count (stack d (tape w)),(now d w).mpr h⟩

theorem exact : Watched.alarm.eventually ((code n).row (stack d (tape w))) ↔
    marked (stack d (tape w)) := by
  rw [source,installed]
  exact ((slot n (stack d (tape w))).reading (timed d w) (sufficient d w)).1

theorem first (h : parity w=true) :
    let v := stack d (tape w)
    let s := slot n v
    Watched.Control.First ((code n).row v) (s.time+(55+129*distance s.time n)) := by
  dsimp only
  rw [installed]
  exact ((slot n _).reading (timed d w) (sufficient d w)).2.1 h

theorem earlier :
    let v := stack d (tape w)
    ∀ i<count v, ¬goal.marked (iterateSource CTS.next (initial v) i) ∧
      ∃ r m, 0<m ∧ r+m≤ticks v ∧ (reader n v).State
        (iterateSource CTS.next (initial v) i) r ∧ Scan.command prog (reader n v) r m := by
  intro v i hi
  obtain ⟨r,m,_,a,b,c,h⟩ := (real n d w).earlier (table n v) ((reader n v).start rfl) hi
  exact ⟨(history d w).2.1 i hi,r,m,a,b,c,h⟩

theorem lastMove :
    let v := stack d (tape w)
    let c := reader n v
    ∃ r m, 0<m ∧ r+m=ticks v ∧ c.State (last w) r ∧ Scan.command prog c r m := by
  intro v c
  have e {s : CTS.Config prog} {u k t : Nat} (a : c.State s u)
      (q : Scan.Path prog c u (k+1) t) :
      ∃ r m, 0<m ∧ r+m=t ∧ c.State (iterateSource CTS.next s k) r ∧ Scan.command prog c r m := by
    induction k generalizing s u with
    | zero =>
      cases q with
      | step b tail =>
        cases tail
        exact ⟨_,_,((c.transition (table n v) a).2 _ b).1,rfl,a,b⟩
    | succ k ih =>
      cases q with
      | step b tail => exact ih (((c.transition (table n v) a).2 _ b).2) tail
  have h : Scan.Path prog c 0 (count v-1+1) (ticks v) := by
    have t : 4≤3*count v := sufficient d w
    rw [Nat.sub_add_cancel (by omega : 1≤count v)]
    exact real n d w
  have q := e (c.start (w:=v) rfl) h
  have g : iterateSource CTS.next (CTS.initial prog v) (count v-1)=last w := (before d w).1
  rw [g] at q
  exact q

theorem tap :
    let v := stack d (tape w)
    let s := slot n v
    let c := reader n v
    c.tap (s.j+1)=s.pin ∧ c.row s.u s.pin=parity w ∧
      run ((code n).row v) s.time (s.base+31)=parity w := by
  intro v s c
  obtain ⟨a,b⟩ := s.sender (w:=v) (v:=[]) (a:=parity w) (timed d w)
  rw [s.focus] at a
  rw [installed]
  exact ⟨s.focus v,a,b⟩

theorem contrast (h : parity w=true) :
    let v := stack d (tape w)
    let s := slot n v
    let c := reader n v
    ∃ u, c.E+u=launch s.j [false] ∧ Rightmost (c.row s.u) (c.row u) s.pin := by
  intro v s c
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (bound d w [false])
  have t := timed d w
  rw [h] at t
  have b := (s.clock v).contrast (n:=s.u) (j:=s.j) (w:=[]) t (m:=u) e.symm
  rw [s.focus] at b
  exact ⟨u,e.symm,b⟩

theorem diagnostic (b : Bool) :
    let v := stack d (tape w)
    let s := slot n v
    Watched.alarm.eventually (trial (run ((code n).row v) s.time) (s.base+31) b) ↔ b=true := by
  dsimp only
  rw [installed]
  exact ((slot n _).reading (timed d w) (sufficient d w)).2.2 b

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Parity.Layers
