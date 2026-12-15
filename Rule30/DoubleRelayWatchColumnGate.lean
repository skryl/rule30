import Rule30.DoubleRelayWatchColumnTime

/-!
The binary bank feeds the key directly. Only the low 17 bits and
the known periodic wall appear in the receiver continuation. There
is no input-dependent test in that continuation.
-/
namespace Rule30.Two.Feedback.Five.Watch.Window
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare
open Recurrent

def target (t : Nat) : Row := fun j => Key.stencil (index t) true (j+pin t)
def center (t w : Nat) : Int := pin t+9*↑w
def place (t w : Nat) (x : Row) : Row := fun j => x (j-center t w)

variable {t w a : Nat} {z x : Row}

theorem stencil (h : Routing.Op.LeftEq (fun j => z (j+pin t)) (target t)) :
    Key.Open z (index t) true := by
  apply Key.preserved (Key.opens z 0 (index t) true)
  intro i hi
  have b := h (i-pin t) (by unfold pin;omega)
  change z (i-pin t+pin t)=_ at b
  rw [target,Int.sub_add_cancel] at b
  rw [b,(Key.reaches ..).1,Key.destination,if_pos hi,Key.stencil]

theorem drive (t w : Nat) (x : Row) :
    (fun j => run (place t w x) (13*w) (j+pin t))=OutPort.front x w := by
  funext j
  unfold place
  rw [translate,OutPort.front,center]
  congr 1;omega

theorem openBank (h : OutPort.Armed x (OutPort.binary a w) (target t)) (fit : a<2^w) :
    Key.Open (run (place t w x) (13*w)) (index t) true ∧
    run (place t w x) (13*w) (pin t)=(x 0 && decide (a=0)) := by
  obtain ⟨s,r,_⟩ := OutPort.terminal h fit
  refine ⟨stencil ?_,?_⟩
  · rw [drive];exact s
  have m := congrFun (drive t w x) 0
  rw [Int.zero_add] at m
  exact m.trans r

theorem gate (h : OutPort.Armed x (OutPort.binary a w) (target t)) (fit : a<2^w)
    (b : Blank x) (enough : 13*w≤t) :
    Report (place t w x) (x 0 && decide (a=0)) (13*w+lag t) := by
  obtain ⟨p,e⟩ := openBank h fit
  have f : Blank (place t w x) := by
    obtain ⟨j,r⟩ := b
    exact ⟨j+center t w,fun i hi => r _ (by omega)⟩
  rw [← e]
  exact late f enough p

theorem Blank.run (b : Blank x) (k : Nat) : Blank (Rule30.run x k) := by
  obtain ⟨j,r⟩ := b
  refine ⟨j+k,?_⟩
  induction k with
  | zero =>
    intro i hi;exact r _ (by omega)
  | succ k ih =>
    intro i hi
    rw [Rule30.run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem Blank.edit (b : Blank x) (i : Int) : Blank (toggle x i) := by
  obtain ⟨j,r⟩ := b
  refine ⟨max j (i+1),?_⟩
  intro k hk
  rw [toggle,if_neg (by omega),r _ (by omega)]

theorem Blank.shift (b : Blank x) (i : Int) : Blank (fun j => x (j-i)) := by
  obtain ⟨j,r⟩ := b
  exact ⟨j+i,fun _ h => r _ (by omega)⟩

theorem Blank.place (b : Blank x) (t w : Nat) : Blank (Window.place t w x) :=
  b.shift _

end Rule30.Two.Feedback.Five.Watch.Window
