import Rule30.WatchHeadCanalNearClock

/-! A fixed interval for all promised inputs through capacity B.
Only the length-dependent excess of the uncompressed western field
is removed. The transmitter remains the independent Cable packet. -/
namespace Rule30.SparseTag.Tide.Near
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost breaks pulse)
open Cable.Oscillator (count calibrated)
open Two.Feedback.Five.Watch
set_option maxRecDepth 4500
open Beat (tempo)

def edge (B : Nat) := Beat.boundary B-↑(saved (tempo B))
def width (B : Nat) := (edge B-Flare.site 0).toNat
def input (B : Nat) (w : Bits) := slide (tempo B) (Beat.input B w)
def code (B : Nat) := Beat.encode (width B) (input B)
def autoCode := Beat.stack width input

private theorem sizeOfCode (d : Nat) (f : Bits → Row) (w : Bits) :
    (Beat.encode d f).start w=9 ∧ ((Beat.encode d f).data w).length=d :=
  ⟨rfl,List.length_ofFn⟩

theorem sizeOfPatch (B : Nat) (w : Bits) :
    (code B).start w=9 ∧ ((code B).data w).length=width B := sizeOfCode _ _ _

theorem shorter (B : Nat) : width B+saved (tempo B)=Beat.width B := by
  have l := (Focus.Path.seed program).decreasing (show 0<3*deadline B+2 by omega)
  have p : (Focus.Path.seed program).tap 0≤radius := by
    have r : (Focus.Path.seed program).d≤radius := (enough [] 0).1
    unfold Fast.Clock.tap
    omega
  have e := Cable.Oscillator.coordinate (tempo B)
  unfold width edge Beat.width Beat.boundary Cable.Oscillator.home
    Fixed.rightEdge Flare.site saved
  omega

variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool)

def start := slide (tempo B) (Beat.start B xs n b)

variable (a : size xs.length n≤B)
include a

def clock (a : size xs.length n≤B) := retime (tempo B) (Beat.clock B xs n b a)

omit a in
private theorem row_eq (T : Nat) (q : Fast.Clock) (x : Row) (e : q.x=x) :
    (retime T q).x=slide T x := congrArg (slide T) e

theorem actual : (clock B xs n b a).x=start B xs n b :=
  row_eq _ _ _ (Beat.actual B xs n b a)

theorem loaded : (clock B xs n b a).Loaded program :=
  programmed _ _ (Beat.loaded B xs n b a)

theorem enabled :
    Key.Open (run (start B xs n b) (tempo B)) (Window.index (tempo B)) true :=
  gateShift (Beat.synced B xs n b a)

theorem encoded : (code B).row (raw xs n b)=start B xs n b := by
  apply Beat.assemble (edge B) (input B)
  · rw [input,Beat.selected];rfl
  · exact (Window.armed (enabled B xs n b a)).1
  intro i h
  unfold start slide
  apply Beat.blank B xs n b a
  unfold edge at h;omega

theorem ready :
    Window.Report (start B xs n b) b (Window.date (tempo B)) ∧
    Window.Rhythm (start B xs n b) b 0 (due (tempo B)) := by
  have k := shifted (Beat.synced B xs n b a)
  rw [Beat.released B xs n b a] at k
  exact k

theorem station (i : Int) (h : i≤Window.pin (tempo B)) (t : Nat) (l : t<tempo B) :
    run (start B xs n b) t i=run (Cable.Oscillator.idle (tempo B)) t (i+↑(saved (tempo B))) := by
  rw [start,moves,slide,Beat.unchanged B xs n b a _ l _ (by
    have := sensor (tempo B);omega)]

end Rule30.SparseTag.Tide.Near
