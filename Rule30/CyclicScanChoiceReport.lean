import Rule30.CyclicScanChoiceCode

/-! One stationary detector on all literal inputs B a₀0 a₁0 ...
The raw first letter and the survival bit both matter. Changing the
first letter on the already reached row gives the exact other future. -/
namespace Rule30.CyclicScan.Choice
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def orbit (r : Nat) (b : Bool) (w : Word) := run ((code r).row (input b w))
def laps (r : Nat) (b : Bool) (m : Nat) := cycles (Gate.stage m) (links r m) b
def date (r : Nat) (b : Bool) (m : Nat) := 26*laps r b m+73
def changed (r : Nat) (b : Bool) (w : Word) :=
  let y := orbit r b w
  let t := Gate.stage w.length
  Meter.splice y t (CyclicBank.edit (y t) (offset (links r w.length)))

variable (r : Nat) (b : Bool) (w : Word)

theorem launch : Bridge (orbit r b w) (Gate.stage w.length) (links r w.length) b := by
  rw [orbit,encoded];exact compatible r b w

theorem snapshot :
    orbit r b w (Gate.stage w.length)=after (pairs w) (links r w.length) b := by
  rw [orbit,encoded,after,pairs.length];rfl

theorem ports :
    let x := orbit r b w (Gate.stage w.length)
    let n := links r w.length
    x (offset n)=b ∧ x (portAt n)=decide (0<w.count true) := by
  dsimp only
  rw [snapshot]
  obtain ⟨u,v⟩ := incoming (pairs w) (links r w.length) b
  rw [v,Gate.survives,pairs.high]
  exact ⟨u.real,rfl⟩

theorem meaning : call (orbit r b w) (Gate.stage w.length) (links r w.length) ↔
    Stops (start b w) := by
  rw [call,(ports r b w).1,(ports r b w).2,stops]
  simp only [decide_eq_false_iff_not, Nat.not_lt, Nat.le_zero]

theorem correct : (∃ t, Meter.alarm (orbit r b w) t) ↔ Stops (start b w) :=
  (launch r b w).detect.trans (meaning r b w)

theorem firstDate (t : Nat) :
    CyclicScan.Canal.first (orbit r b w) t ↔ Stops (start b w) ∧ t=date r b w.length := by
  rw [(launch r b w).first,meaning];rfl

theorem earlier (m : Nat) : date r false m=date r true m+26 := by
  rw [date,date,laps,laps,links,advance (CyclicScan.Canal.common r m)];omega

theorem release (h : Stops (start b w)) :
    Meter.Released (orbit r b w) (laps r b w.length) ∧
    Meter.Active (Meter.restore (orbit r b w) (laps r b w.length)) := by
  have z := (launch r b w).positive ((meaning r b w).mpr h)
  exact ⟨z.release,z.cancel⟩

theorem quiet (h : ¬Stops (start b w)) : Meter.Active (orbit r b w) :=
  ((launch r b w).negative (mt (meaning r b w).mp h)).active

theorem sameRow : CyclicBank.edit (orbit r b w (Gate.stage w.length))
    (offset (links r w.length))=orbit r (!b) w (Gate.stage w.length) := by
  rw [snapshot,snapshot,toggle]

theorem afterEdit :
    Bridge (changed r b w) (Gate.stage w.length) (links r w.length) (!b) ∧
    (changed r b w (Gate.stage w.length)=orbit r (!b) w (Gate.stage w.length)) := by
  have h := launch r b w
  have z : changed r b w (Gate.stage w.length)=orbit r (!b) w (Gate.stage w.length) := by
    dsimp only [changed]
    rw [Meter.splice.same,sameRow]
  refine ⟨⟨h.room,h.far,?_,?_,?_⟩,z⟩
  · intro t l
    dsimp only [changed];rw [Meter.splice.left l];exact h.past t l
  · rw [z];exact (launch r (!b) w).face
  dsimp only [changed];exact fun _ => Meter.splice.after _

theorem intervention :
    ((∃ t, Meter.alarm (changed r b w) t) ↔ Stops (start (!b) w)) ∧
    (∀ t, CyclicScan.Canal.first (changed r b w) t ↔
      Stops (start (!b) w) ∧ t=date r (!b) w.length) := by
  obtain ⟨q,e⟩ := afterEdit r b w
  have h : call (changed r b w) (Gate.stage w.length) (links r w.length) ↔
      Stops (start (!b) w) := by rw [call,e,←meaning,call]
  refine ⟨q.detect.trans h,?_⟩
  intro t;rw [q.first,h];rfl

end Rule30.CyclicScan.Choice
