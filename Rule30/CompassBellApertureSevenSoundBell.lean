import Rule30.CompassBellApertureSevenSoundCorridor
import Rule30.CompassBellApertureSevenSoundImpact

/-!
One continuous four-cell alarm suffices. The eastern pin is high
at every preceding 1110. The marked arrival changes it at the last
pulse. The four-cell face itself breaks twelve ticks later.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound
open Rotor.Front.Pair.Compass.Queue.Tower (trial identity)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry

def pulses (m : Nat) := 87+129*m
def Request (s : Row) := Ticks s ∧ s 4=false

structure Report (s : Row) (m : Nat) : Prop where
  first : Break s (13*pulses m+12)
  earlier : ∀ i<13*pulses m,Ticks (run s i) → run s i 4=true
  ready : Request (run s (13*pulses m))
  reset : Rings (trial (run s (13*pulses m)) 4 true)

structure Ongoing (s : Row) : Prop where
  same : Rings s
  high : ∀ i,Ticks (run s i) → run s i 4=true

theorem count (m : Nat) : 13*pulses m=contact m := by unfold pulses contact;omega
theorem time (m : Nat) : 13*pulses m+12=arrival m+1 := by unfold pulses arrival;omega

theorem fires {m n : Nat} (a : 0<m) (h : m≤n) : Report (masked n m true) m := by
  obtain ⟨p,l,g,f⟩ := delivery a h
  have u := outcome n m true
  rw [if_pos ⟨rfl,h⟩,←time m] at u
  refine ⟨u,?_,?_,?_⟩
  · intro i v w
    exact p i (by rw [←count];exact v) ((u.cadence _ (by omega)).mp w)
  · exact ⟨(u.cadence _ (by omega)).mpr (by omega),by rw [count,g]⟩
  rw [count]
  have z : Canal.Lower (trial (run (masked n m true) (contact m)) 4 true) 0 0 := f.1
  exact quiet z (Canal.absent (n:=0) f.forever)

theorem missed {n m : Nat} {b : Bool} (a : 0<m) (q : ¬(b=true ∧ m≤n)) :
    Ongoing (masked n m b) := by
  have e := outcome n m b
  rw [if_neg q] at e
  exact ⟨e,fun i v => onTime a q i ((e.cadence i).mp v)⟩

theorem Report.cause {s : Row} {m : Nat} (h : Report s m) (v : Bool) :
    alarmBit.eventually (trial (run s (13*pulses m)) 4 v) ↔ v=false := by
  cases v
  · rw [iff_true_intro rfl,iff_true,←h.ready.2,identity]
    exact ⟨12,by rw [←run_add];exact h.first.first.1⟩
  exact iff_of_false h.reset.safe.1 (by decide)

theorem Report.request {s : Row} {m : Nat} (h : Report s m) :
    Request (run s (13*pulses m)) ∧ ∀ t<13*pulses m,¬Request (run s t) :=
  ⟨h.ready,fun i l q => Bool.false_ne_true (q.2.symm.trans (h.earlier i l q.1))⟩

theorem exactPulse {m : Nat} (a : 0<m) (n : Nat) (b : Bool) :
    (∃ i,Request (run (masked n m b) i)) ↔ FirstMark.marked [b] ∧ m≤n := by
  rw [source]
  constructor
  · rintro ⟨i,q⟩
    apply Classical.byContradiction;intro z
    exact Bool.false_ne_true (q.2.symm.trans ((missed a z).high _ q.1))
  rintro ⟨rfl,h⟩
  exact ⟨_,(fires a h).ready⟩

end Rule30.Watched.Control.Seven.Edge.Sound
