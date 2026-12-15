import Rule30.CompassBellApertureTimed

/-!
For the generated-mark family the smaller alarm 01 at sites −1,0
already suffices. Every six ticks the raw head test at site zero
is low exactly at a marked command up to and including the first.
At the intervening three-tick passes it can be low without a report.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture

def pairAlarm : Detector := ⟨-1,[false,true],by decide⟩

theorem pair_at (x : Row) : pairAlarm.fires x ↔ x (-1)=false ∧ x 0=true := by
  constructor
  · intro a
    exact ⟨a ⟨0,by decide⟩,a ⟨1,by decide⟩⟩
  rintro ⟨p,q⟩ ⟨i,h⟩
  change i<2 at h
  rcases (by omega : i=0 ∨ i=1) with rfl|rfl
  · exact p
  exact q

theorem pair_follows {x : Row} (h : station.fires x) : pairAlarm.fires x :=
  (pair_at x).mpr ((lit x).mp h).2

theorem waiting_of_quiet {w : Tape} {k : Nat}
    (h : ∀ t<3*k, ¬station.fires (run (board 3 w) t)) : Waiting 3 w k := by
  intro j b g
  obtain ⟨i,r⟩ := earliest (T:=3) (w:=w) ⟨j,g⟩
  have l : i≤j := Nat.le_of_not_gt (fun e => r.1 j e g)
  exact h _ (by omega : 3*i+1<3*k) (r.signal (by decide)).1

private theorem quiet_pass {w : Tape} (h : ¬Test w) (u : Nat) (a : u<3) :
    ¬pairAlarm.fires (run (board 3 w) u) := by
  rw [pair_at]
  have g := aligned 3 w
  rcases (by omega : u=0 ∨ u=1 ∨ u=2) with rfl|rfl|rfl
  · simp [run,g.high]
  · intro e
    exact h ((hit ..).mp (g.gate.mp e.2))
  have b := (g.follows (by decide) (fun e => h ((hit ..).mp e)) 2 (by decide)).read
  rw [b]
  simp [lamp]

theorem Waiting.pair {w : Tape} {k : Nat} (h : Waiting 3 w k) (t : Nat) (a : t<3*k) :
    ¬pairAlarm.fires (run (board 3 w) t) := by
  have b : t/3<k := by omega
  have before : Waiting 3 w (t/3) := fun i z => h i (by omega)
  rw [show t=3*(t/3)+t%3 by omega,run_add,(before.passes (by decide)).1]
  exact quiet_pass (h _ b) _ (by omega)

theorem pair_correct (w : Tape) :
    pairAlarm.eventually (board 3 w) ↔ station.eventually (board 3 w) := by
  constructor
  · rintro ⟨t,g⟩
    apply Classical.byContradiction
    intro h
    have a : Waiting 3 w (t+1) := waiting_of_quiet (fun i _ u => h ⟨i,u⟩)
    exact a.pair t (by omega) g
  rintro ⟨t,g⟩
  exact ⟨t,pair_follows g⟩

theorem pair_first {w : Tape} {j : Nat} (a : FirstLit (board 3 w) (3*j+1)) :
    pairAlarm.fires (run (board 3 w) (3*j+1)) ∧
      ∀ t<3*j+1, ¬pairAlarm.fires (run (board 3 w) t) := by
  have b : Waiting 3 w j := waiting_of_quiet (fun t h => a.2 t (by omega))
  refine ⟨pair_follows a.1,?_⟩
  intro t h
  by_cases e : t<3*j
  · exact b.pair _ e
  rw [show t=3*j by omega,(b.passes (by decide)).1,pair_at,(aligned _ _).high]
  simp

theorem next_zero {w : Tape} (a : w 0=false) (b : w 1=true) : Test (advance 3 w) := by
  have m : Matches w 2 2 := by
    intro i h
    rcases (by omega : i=0 ∨ i=1) with rfl|rfl
    · exact a
    exact b
  have e : Matches (advance 3 w) 2 0 := m.step (by decide) (by decide) (by decide +kernel)
  rw [e.test (by decide)]
  decide

namespace Generated

theorem pair_signal (w : Symbols) :
    Halts CTS.next target.marked (CTS.initial program (payload w)) ↔
      pairAlarm.eventually (code.row w) := by
  rw [Generated.correct,code,Train.installed,pair_correct]

theorem pair_timed {w : Symbols} {j : Nat} (h : FirstMark (source w) j) :
    pairAlarm.fires (run (code.row w) (6*j+1)) ∧
      ∀ t<6*j+1, ¬pairAlarm.fires (run (code.row w) t) := by
  have e := timed h
  rw [code,Train.installed,show 6*j=3*(2*j) by omega] at e ⊢
  exact pair_first e

theorem prior {w : Symbols} {j : Nat} {c : State} (h : Clear (source w) j c) :
    Waiting 3 (Train.stream (layout w)) (2*j) := by
  apply waiting_of_quiet
  intro t a
  rw [←Train.installed]
  exact during h (by omega)

theorem launch {w : Symbols} {j : Nat} {c : State} (h : Clear (source w) j c) :
    let x := run (code.row w) (6*j)
    x (-1)=true ∧ (x 0=false ↔ Mark c) ∧
      (Rule30.step x 0=true ↔ Mark c) := by
  let x := run (code.row w) (6*j)
  have align : Aligned 3 0 x := by
    rw [show x=run (code.row w) (6*j) from rfl,code,Train.installed,
      show 6*j=3*(2*j) by omega,((prior h).passes (by decide)).1]
    exact aligned _ _
  have g : Rule30.step x 0=true ↔ Mark c := by
    constructor
    · intro f
      apply Classical.byContradiction
      intro q
      have z : Clear (source w) (j+1) (CTS.next c) := h.add (.step q (.done _))
      have m := (prior z) (2*j) (by omega)
      have r := align.gate.mp f
      unfold x at r
      rw [code,Train.installed,show 6*j=3*(2*j) by omega,
        ((prior h).passes (by decide)).1,hit] at r
      exact m r
    intro mark
    have u : FirstMark c 0 := ⟨mark,fun j a => by omega⟩
    have d := (pair_at _).mp (pair_timed (h.transfer u)).1
    rw [run_add] at d
    exact d.2
  refine ⟨align.high,?_,g⟩
  constructor
  · intro b
    apply Classical.byContradiction
    intro q
    have z : Clear (source w) (j+1) (CTS.next c) := h.add (.step q (.done _))
    have off := prior z
    have f := off (2*j) (by omega)
    have f' := off (2*j+1) (by omega)
    rw [word] at f'
    rw [code,Train.installed,show 6*j=3*(2*j) by omega,
      ((prior h).passes (by decide)).1,show (0:Int)=↑(0:Nat) from rfl,upper] at b
    apply f' (next_zero b _)
    cases a : word 3 (Train.stream (layout w)) (2*j) 1 with
    | true => rfl
    | false => exact False.elim (f ⟨b,a⟩)
  exact fun q => (align.gate.mp (g.mpr q)).1

end Generated
end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture
