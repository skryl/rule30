import Rule30.ForwardLoomSparkShortBeat
import Rule30.WatchHeadCanalNearUnrestricted

/-! The bit that tells the legal launches apart is itself the
receiver pin. Restoring just that bit, or assigning zero there
with an arbitrary upper suffix, keeps the clock in phase. -/
namespace Rule30.ForwardLoom.Spark.Source.Short
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue (launch)
open Column.Heartbeat (pulse breaks lost)
open Two.Feedback.Five.Watch
open SparseTag.Tide (Near.trim Near.slide Near.due Near.saved)
open SparseTag.Tide
open Focus.Path (state live)
set_option maxRecDepth 5000
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → invert

variable (n : Nat)

def boundary := run (device.row (full n)) (ticks n)
def change := invert (boundary n) (Window.pin (ticks n))

theorem original : boundary n (Window.pin (ticks n))=true :=
  (contact n (Nat.le_refl (n+1))).mpr rfl

theorem single (i : Int) : change n i≠boundary n i ↔ i=Window.pin (ticks n) := by
  rw [change,invert];split <;> simp_all

theorem sameEdit : change n=Near.slide (ticks n) (edit n) := by
  have h := Near.sensor (ticks n)
  rw [Cable.Oscillator.coordinate,←geometry] at h
  funext i
  by_cases a : i=Window.pin (ticks n)
  · subst i
    rw [change,invert,if_pos rfl,boundary,layout (w:=full n) n (width n (Nat.le_refl _)),
      Near.moves,Near.slide,Near.slide,edit,invert,if_pos (by unfold key;omega),release]
  rw [change,invert,if_neg a,boundary,layout (w:=full n) n (width n (Nat.le_refl _)),
    Near.moves,Near.slide,Near.slide,edit,invert,if_neg (by unfold key;omega),release]

theorem blocked {y : Row}
    (f : ∀j<Window.pin (ticks n),y j=boundary n j) (c : y (Window.pin (ticks n))=false) :
    ¬rings y ∧ ∀i,Gate.patched (device.row (full n)) y (ticks n) i 2=pulse i := by
  have a : Key.Open (boundary n) (Window.index (ticks n)) true := by
    rw [boundary,layout (w:=full n) n (width n (Nat.le_refl _))]
    exact Near.gateShift (Near.activate _ (opening n _ (width n (Nat.le_refl _))))
  obtain ⟨g,q⟩ := Near.freeze (Key.preserved a f) c
  refine ⟨g,?_⟩
  intro i
  rw [Gate.patched]
  split
  · exact ((reportAt n (Nat.le_refl (n+1))).2.prior i
      (by unfold Near.due Window.date;omega)).trans (by
        rw [Column.Heartbeat.pattern];simp)
  rw [q,Nat.add_sub_of_le (by omega)]

theorem veto :
    ¬rings (change n) ∧
    ∀i,Gate.patched (device.row (full n)) (change n) (ticks n) i 2=pulse i :=
  blocked n (fun j l => by rw [change,invert,if_neg (by omega)])
    (by rw [change,invert,if_pos rfl,original];rfl)

end Rule30.ForwardLoom.Spark.Source.Short
