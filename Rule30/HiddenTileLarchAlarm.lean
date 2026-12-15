import Rule30.HiddenTileLarchVeto

/-! One fixed detector on the two moving rays. Its only state
besides the 101-phase clock is whether the first ray still
agrees with stock. A positive alarm identifies the exact
start of a new occupied raw job. -/
namespace Rule30.HiddenTile.Larch
open Ruler (frame)
open Fir (view)
open Oak (Strike)

def alarm (r : Nat → Row) (t : Nat) := arrival r t ∧ r t t=false
def fires (r : Nat → Row) := ∃t,alarm r t

variable {w k d j : Nat} {b : Bool} {r : Nat → Row} {x : Row}

theorem Trace.alarmAt (g : Trace r w k b) (a : Follow r x)
    (h : Approach x b (trial w (epoch k b))) (t : Nat) :
    alarm r t ↔ t=contact w k b ∧ b=true := by
  have e := congrFun (a (trial w (epoch k b))) 0
  rw [view,Int.add_zero,h.2.2] at e
  change r (contact w k b) (contact w k b)=(!b) at e
  rw [alarm,g.1]
  by_cases u : t=contact w k b
  · rw [u,e];simp
  simp [u]

theorem alarmAt (l : size≤w) (k : Nat) (b : Bool) (t : Nat) :
    alarm (run (board w k b)) t ↔ t=contact w k b ∧ b=true := by
  have g := (installed w k b).send.1.cross (by unfold size at *;omega)
  rw [home] at g
  exact (outcome l k b).2.alarmAt (follow _) g t

theorem decisions (l : size≤w) (k : Nat) (b : Bool) :
    let x := board w k b
    (fires (run x) ↔ Cedar.occupied (Oak.window (transmitter x w k))) ∧
    (fires (run x) ↔ Cedar.occupied (Oak.window (aperture (run x) w (epoch k b)))) := by
  have g := outcome l k b
  dsimp only at g ⊢
  rw [g.1.2,g.2.reached]
  simp [fires,alarmAt l]

theorem vetoQuiet (l : size≤w) (k : Nat) (a : Strike d j) :
    ¬fires (edit w k d j) ∧
    ∀i,i≤epoch k false → ¬Cedar.occupied (Oak.window (aperture (edit w k d j) w i)) := by
  have h := (installed w k true).veto a
  have p := h.cross (by unfold size at *;omega)
  rw [edit.start] at p
  have g := veto l k a
  constructor
  · rintro ⟨t,z⟩
    have v := (g.alarmAt (edit.tail _ _ a) p t).mp z
    exact Bool.false_ne_true v.2
  intro i e
  rw [(g.2 i e).2]
  simp

theorem idleQuiet (l : size≤w) : ¬fires (run (idle w)) := by
  rintro ⟨t,g⟩
  exact (forever l t).2 g.1

end Rule30.HiddenTile.Larch
