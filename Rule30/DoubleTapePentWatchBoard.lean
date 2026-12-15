import Rule30.DoubleTapePentWatchGapEdit

/-! During a three-pass instruction, the first two operations restore
the entry state and the final pass accepts a single live input bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


abbrev Bits := Nat → Bool
def code (e u : Bits) : Program := fun i => ask (e i) (u i)

def Ready (e u : Bits) (i : Nat) (x : Row) (q : State) :=
  Stream.Ready (stream (code e u)) (3*i) x q

def checkpoint (x : Row) (b : Bool) := Word.write (run x 13132) b
def resume (x : Row) (b : Bool) := run (checkpoint x b) 6033

variable {p : Program} {e u : Bits} {i j t : Nat} {x : Row} {q : State}

theorem present (h : Stream.Ready (stream p) j x q) : Site x (stream p j) q :=
  site h.prepared h.2 (length _ _)

theorem advance (h : Stream.Ready (stream p) j x q) :
    Stream.Ready (stream p) (j+1) (run x 6566) ((stream p j).next q) := by
  have a := h.step.2
  rw [Loop.period,length] at a
  exact a

theorem safe (h : Stream.Ready (stream p) j x q) (l : t<6566)
    (a : alarm.fires (run x t)) : t=0 :=
  (present h).aligned (present (advance h)) l a

theorem Ready.back (h : Ready e u i x q) :
    Stream.Ready (stream (code e u)) (3*i+2) (run x 13132) q := by
  have k := advance (advance h)
  rw [←run_add,first,second] at k
  change Stream.Ready _ _ _ ((table (unturn (e i))).next ((sample (e i)).next q)) at k
  rw [table_next,restore] at k
  exact k

theorem Ready.input (h : Ready e u i x q) (b : Bool) :
    Input (checkpoint x b) (Stream.tape (stream (code e u)) (3*i+3)) q b := by
  have a := h.back.prepared
  rw [third] at a
  exact written (d:=u i) a h.back.2 b

theorem Ready.next (h : Ready e u i x q) (b : Bool) :
    Ready e u (i+1) (resume x b) ((literal b).next q) := by
  rw [Ready,Nat.mul_succ]
  exact (h.input b).finish

theorem Ready.early (h : Ready e u i x q) (l : t<13665) :
    alarm.fires (run x t) ↔ t=0 ∧ e i=true ∧ q=0 := by
  have a := present h
  rw [first] at a
  change Site x (sample (e i)) q at a
  by_cases k : t<6566
  · have det : alarm.fires x ↔ e i=true ∧ q=0 := by
      cases v : e i
      · rw [v,sample] at a
        exact iff_of_false (a.miss (by rw [table_next];decide)) (by simp)
      rw [v,sample] at a
      exact a.detect.trans (by simp)
    constructor
    · intro y
      have g := safe h k y
      subst t
      exact ⟨rfl,det.mp y⟩
    rintro ⟨rfl,d⟩
    exact det.mpr d
  refine iff_of_false ?_ (by omega)
  intro z
  by_cases g : t<13132
  · rw [show t=6566+(t-6566) by omega,run_add] at z
    have j := safe (advance h) (by omega) z
    rw [j,run] at z
    have a := present (advance h)
    rw [second] at a
    exact a.miss (code e u i).first.guard z
  rw [show t=13132+(t-13132) by omega,run_add] at z
  have j := safe h.back (by omega) z
  rw [j,run] at z
  have v := present h.back
  rw [third] at v
  exact v.miss (code e u i).last.guard z

theorem Ready.late (h : Ready e u i x q) (b : Bool) (l : t<6033) :
    ¬alarm.fires (run (checkpoint x b) t) :=
  (h.input b).quiet (present (h.next b)) l

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
