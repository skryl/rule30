import Rule30.CyclicScanHubCode

/-! A new state at any tick can use the same all-time observer whenever
its own unedited future supplies a valid contact on the original date. -/
namespace Rule30.CyclicScan.Hub
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

/-- A terminal receipt retains prior silence, contact and perpetual behavior. -/
structure Report (y : Nat → Row) (s n : Nat) (b d : Bool) : Prop extends Choice.Bridge y s n b where
  bit : y s (Choice.portAt n)=d

variable {x z : Row} {s n t : Nat} {b d e : Bool} {y : Nat → Row}

theorem earlier (h : CyclicScan.Canal.Room s n)
    (q : Lower (run x (s-t)) (Choice.station n) 4) (l : t≤s) : Lower x 41 (11+t) := by
  have f := CyclicScan.Canal.rewind _ q
  let j := (s-t)%17+4*((s-t)/17)
  have a : j<n := h.bound (s-t) (by omega)
  have v := Coupler.downstream f (n-j-1)
  rw [show Choice.station n-41*↑((s-t)%17+4*((s-t)/17):Nat)-41*↑(n-j-1:Nat)=41 by
    unfold Choice.station CyclicScan.Canal.base j;omega] at v
  have := h.phase
  exact v.phase (by unfold j;omega)

theorem Report.amend (r : Report y s n b d) {a k : Nat} (date : s=a+k)
    (h : Entry (run z k) (Choice.portAt n) (Choice.target n b) e) :
    Report (Meter.splice y a z) s n b e := by
  subst s
  have c := Vote.Ready.face h
  refine ⟨⟨r.room,r.far,?_,by rw [Meter.splice.right];exact c,?_⟩,?_⟩
  · intro i l
    by_cases u : i<a
    · rw [Meter.splice.left u];exact r.past _ l
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
    rw [Meter.splice.right]
    apply earlier r.room _ (by omega)
    rw [←run_add,show m+(a+k-(a+m))=k by omega]
    exact c.1
  · intro i
    rw [Nat.add_assoc,Meter.splice.right,Meter.splice.right,run_add]
  rw [Meter.splice.right];exact h.2.2

theorem Report.detector (r : Report y s n b d) :
    let fire := b=true ∨ d=false
    ((∃ i, Meter.alarm y i) ↔ fire) ∧
    (∀ i, CyclicScan.Canal.first y i ↔ fire ∧ i=26*Choice.cycles s n b+73) ∧
    (fire → Meter.Trigger y (Choice.cycles s n b)) ∧ (¬fire → Meter.Active y) := by
  have h : Choice.call y s n ↔ b=true ∨ d=false := by
    rw [Choice.call,Choice.offset,r.face.real,r.bit]
  exact ⟨r.detect.trans h,fun i => by rw [r.first,h],
    fun v => r.positive (h.mpr v),fun v => (r.negative (mt h.mp v)).active⟩

theorem report (r : Nat) (v : Board) (b : Bool) (w : Input) :
    Report (run (seed r v b w)) (v.done (Gate.stage w.length)) (count r w.length v) b
      (!(fold v.rounds (v.result (Gate.survives w)))) :=
  ⟨bridge _ _ _ _,(output _ _ _ _).1⟩

end Rule30.CyclicScan.Hub
