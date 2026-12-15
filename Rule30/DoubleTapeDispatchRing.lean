import Rule30.DoubleTapeDispatchEntry
import Rule30.TwoColumnTransferBound

/-! A single stationary site supplies both the first two-counter
answer and indefinitely many further arithmetic responses. The
cadence is independent of the source table, input and horizon. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
open Ring
open Two.Feedback
set_option Elab.async false

def Stamp (x : Row) (t : Nat) (q : Bool) :=
  First x 0 t q ∧ At (run x (t+9+12117)) false q ∧
  (∀ n, run x (t+10+26667+53334*n) 0=q ∧ run x (t+10+53334+53334*n) 0=(!q)) ∧
  ∀ i k, i<k →
    let y := flip (run x (t+9+12117+readAt i)) 0
    run y (readAt k-readAt i) 0=(!run x (t+9+12117+readAt k) 0)

def Repeating (x : Row) (P : Prop) :=
  Pulse.eventuallyRepeats x ∧ (∃ a : Int, ∀ i≥a, x i=false) ∧
  (accepted x ↔ P) ∧ ∃ t q, (q=true ↔ P) ∧ Stamp x t q

theorem stamp {x : Row} {t : Nat} {q : Bool} (f : First x 0 t q)
    (g : At (run x (t+9+12117)) false q) : Stamp x t q := by
  refine ⟨f,g,?_,?_⟩
  · intro n
    have a := g.overflow n
    rw [←run_add,←run_add,show t+9+12117+(14551+53334*n)=t+10+26667+53334*n by omega,
      show t+9+12117+(41218+53334*n)=t+10+53334+53334*n by omega] at a
    exact a
  intro i k lo
  have e := g.persistent i k lo
  rw [Ring.change,←run_add,←run_add] at e
  exact e

namespace Code
variable (c : Code) (s : Five.State)

def recurring := entry (c.row s) (8*c.delay)

theorem stationary : Stamp (c.recurring s) (8*c.delay-9) (c.result s) := by
  have a := c.enough
  unfold Dispatch.span at a
  obtain ⟨p,h⟩ := c.dock s
  have e : 8*c.delay-9+9=8*c.delay := by omega
  have f := entry.first (c.answer s).1 (e.symm ▸ h :
    Dock (run (c.row s) (8*c.delay-9+9)) 1 (c.result s) p)
  rw [e] at f
  apply stamp f
  rw [e]
  exact entry.start h

theorem repeats {P : Prop} (a : accepted (c.row s) ↔ P) : Repeating (c.recurring s) P := by
  have h := c.stationary s
  have e := (c.answer s).1.accepts.symm.trans a
  refine ⟨h.2.1.periodic,⟨max 1 c.lastSite,?_⟩,h.1.accepts.trans e,_,_,e,h⟩
  intro i lo
  have u := entry.high (c.row s) (8*c.delay) 0 i (by omega)
  exact u.trans ((c.patch s).2 i (by omega))

end Code

namespace Counter
open Two
open Two.Ray (Table)
open Two.Column.Path (complete covers capacity fits)
variable {m : Nat}

def station (p : Table m) (s : Two.Ray.State m) (h : Nat) := (program p s h).recurring 4

theorem timed (p : Table m) (s : Two.Ray.State m) (h : Nat) :
    Repeating (station p s h) (∃ i, i≤h ∧ stopped p (iterateSource (Two.step p) s i)) :=
  (program p s h).repeats 4 (bounded p s h).1

theorem resolved (p : Table m) (s : Two.Ray.State m) {b h : Nat}
    (e : complete s.pc b h) (l : covers s b) :
    Repeating (station p s h) (Halts (Two.step p) (stopped p) s) :=
  (program p s h).repeats 4 (cutoff p s e l).1

theorem six (p : Table m) (s : Two.Ray.State m) (v : m+1≤6) :
    Repeating (station p s (Column.Path.Transfer.cutoff m (capacity s)))
      (Halts (Two.step p) (stopped p) s) :=
  resolved p s (Column.Path.Transfer.complete_six _ _ v) (fits s)

theorem paired (p : Table m) (s : Two.Ray.State m) (v : Column.Path.Transfer.pair p) :
    Repeating (station p s (Column.Path.Height.deadline m (capacity s*2+25)))
      (Halts (Two.step p) (stopped p) s) := by
  let h := Column.Path.Height.deadline m (capacity s*2+25)
  apply (program p s h).repeats 4
  apply (bounded p s h).1.trans
  constructor
  · exact fun ⟨i,_,e⟩ => ⟨i,e⟩
  rintro ⟨i,e⟩
  obtain ⟨j,_,u⟩ := (Reach.First.early p s i).mpr ⟨i,Nat.le_refl _,e⟩
  exact ⟨j,Nat.le_of_lt (Column.Path.Transfer.limit u (fits s) v),u.1⟩

end Counter
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
