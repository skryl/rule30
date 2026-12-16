import Rule30.CompassBellApertureSevenSoundPortRivetTallyEdit

/-! Two real input bits, a generated parity decision, a
stationary loss at source emptiness and another at arbitrary
distance. This four-input sender always decides on its first
visit to the displayed comparison. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Tally

def board (n : Nat) (p : Data) := lay (station n) 8 (lane p)

theorem mounted (n : Nat) (p : Data) : Start (board n p) (station n) p :=
  ⟨lower _ _ _,fun i _=>(upper _ _ _ i).symm⟩

variable {x : Row} {n : Nat} {p : Data}

theorem Start.result (h : Start x (station n) p) :
    Aligned x (station n) p ∧ Both (run x) n (unequal p) ∧
    (Sound.alarmBit.eventually x ↔ halt p) ∧
    ((∃t,Meter.Thirteen.alarm (run x) t) ↔ halt p) ∧
    ((∃t,Sound.alarmBit.fires (near (run x t) (station n))) ↔ halt p) := by
  have v := h.ordinary.both
  have a := (outcome p).symm
  exact ⟨h.aligned,v,v.2.exact.1.trans a,v.2.exact.2.trans a,v.1.exact.1.trans a⟩

theorem Start.controls (h : Start x (station n) p) (g b : Bool) :
    Both (setHead x (station n) g) n g ∧ Both (setWrite x (station n) b) n (!b) ∧
      Both (test x (station n) g b) n (!b) :=
  ⟨(h.assigned g).both,(h.rewritten b).both,(h.tests g b).both⟩

theorem Start.first (h : Start x (station n) p) (u : halt p) :
    (current p 8).tape=[] ∧ (∀k<8,¬CTS.halted (current p k)) ∧
      view x (station n) 8=[] ∧ time 8=30 ∧
      Ring (nearby (run x) (station n)) 0 ∧ Ring (run x) (laps n) := by
  have z := (outcome p).mp u
  have e := terminal z
  have v := h.ordinary.both
  rw [z] at v
  exact ⟨e.1,e.2,(h.aligned 8 (.inl (by decide))).trans e.1,rfl,v⟩

theorem solve (n : Nat) (p : Data) :
    let x:=board n p
    Aligned x (station n) p ∧ (Sound.alarmBit.eventually x ↔ halt p) ∧
      ((∃t,Meter.Thirteen.alarm (run x) t) ↔ halt p) ∧
      (halt p ↔ p.1≠p.2) := by
  have r := (mounted n p).result
  refine ⟨r.1,r.2.2.1,r.2.2.2.1,?_⟩
  rw [outcome]
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide

end Tally

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
