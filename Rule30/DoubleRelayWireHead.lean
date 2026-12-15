import Rule30.DoubleRelayWireRecords

/-!
Instruction positions are relative to one fixed key. A separate
rightmost one advances by thirteen cells on every digit. It provides
a physical clock from which the current position is recovered.
-/
namespace Rule30.Two.Feedback.Five.Watch.Wire
open Recurrent

def horizon (m : Nat) := 13*m
def site (m n : Nat) : Int := Window.center (horizon m) n
def right (m n : Nat) : Int := site m m+1+13*↑(m-n)
def localRow (m n : Nat) (x : Row) : Row := fun i => x (i+site m n)
def view (m : Nat) (ds : Tape) := localRow m ds.length
def target (m : Nat) := Window.target (horizon m)
def time (m n : Nat) := 13*n+Window.lag (horizon m)

structure East (x : Row) (j : Int) : Prop where
  top : x j=true
  far : ∀ i>j,x i=false

structure At (m : Nat) (x : Row) (ds : Tape) (q : Bool) : Prop where
  le : ds.length≤m
  east : East x (right m ds.length)
  live : OutPort.Armed (view m ds x) ds (target m)
  gate : view m ds x 0=q

variable {m n : Nat} {ds : Tape} {q : Bool} {d : OutPort.Digit} {x : Row} {j : Int}

theorem East.run (e : East x j) (t : Nat) : East (Rule30.run x t) (j+t) := by
  induction t with
  | zero => simpa [Rule30.run] using e
  | succ t ih =>
    constructor
    · rw [Rule30.run,Rule30.step,show j+↑(t+1:Nat)-1=j+↑t by omega,ih.top,
        ih.far _ (by omega),ih.far _ (by omega)];rfl
    intro i hi
    rw [Rule30.run,Rule30.step,ih.far _ (by omega),ih.far _ (by omega),ih.far _ (by omega)]
    rfl

theorem East.edit (e : East x j) {i : Int} (p : i<j) : East (toggle x i) j := by
  constructor
  · rw [toggle,if_neg (by omega),e.top]
  intro k hk;rw [toggle,if_neg (by omega),e.far _ hk]

theorem East.blank (e : East x j) : Window.Blank x :=
  ⟨j+1,fun i hi => e.far _ (by omega)⟩

theorem East.unique {k : Int} (e : East x j) (g : East x k) : j=k := by
  rcases Int.lt_trichotomy j k with a|a|a
  · have h := e.far k a;rw [g.top] at h;contradiction
  · exact a
  have h := g.far j a;rw [e.top] at h;contradiction

theorem old (m : Nat) (n : Nat) (p : n≤m) : site m n<right m n := by
  unfold right site Window.center
  omega

theorem earlier (p : n+1≤m) : right m (n+1)+13=right m n := by unfold right;omega

theorem focus (m n : Nat) (x : Row) (t : Nat) (i : Int) :
    run (localRow m n x) t i=run x t (i+site m n) := by
  have a : localRow m n x=fun j => x (j-(-site m n)) := by
    funext j;rw [localRow,Int.sub_neg]
  rw [a,translate,Int.sub_neg]

theorem advance (m : Nat) (d : OutPort.Digit) (ds : Tape) (x : Row) :
    view m ds (run x 13)=OutPort.step (view m (d::ds) x) := by
  funext i
  rw [view,view,OutPort.step,focus,localRow]
  congr 1;rw [List.length_cons,site,site,Window.center,Window.center];omega

theorem At.next (h : At m x (d::ds) q) :
    At m (run x 13) ds (OutPort.sign d q) := by
  have l := h.le
  rw [List.length_cons] at l
  have r := h.east.run 13
  rw [List.length_cons,show ↑(13:Nat)=(13:Int) by rfl,earlier l] at r
  refine ⟨by omega,r,?_,?_⟩
  · rw [advance m d]
    exact h.live.next.1
  rw [advance m d,h.live.next.2,h.gate]

theorem At.opened (h : At m x (d::ds) q) : OutPort.opened (view m (d::ds) x)=d.val :=
  h.live.read.1

theorem At.finished (h : At m x ds q) :
    Routing.Op.LeftEq (OutPort.front (view m ds x) ds.length) (target m) ∧
    OutPort.front (view m ds x) ds.length 0=flow ds q := by
  refine ⟨h.live.finish.1,?_⟩
  induction ds generalizing x q with
  | nil => rw [List.length_nil,OutPort.frontZero,h.gate,flow]
  | cons d ds ih =>
    rw [List.length_cons,OutPort.frontStep,←advance,flow]
    exact ih h.next

theorem launch (m : Nat) (ds : Tape) (x : Row) :
    OutPort.front (view m ds x) ds.length=
      fun j => run x (13*ds.length) (j+Window.pin (horizon m)) := by
  funext j
  rw [OutPort.front,view,focus]
  congr 1;unfold site Window.center;omega

theorem At.openKey (h : At m x ds q) :
    Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Key.Open (run x (13*ds.length))
      (Window.index (horizon m)) true ∧
      run x (13*ds.length) (Window.pin (horizon m))=flow ds q := by
  have g := h.finished
  simp only [launch,Int.zero_add] at g
  exact ⟨Window.stencil g.1,g.2⟩

theorem At.report (h : At m x ds q) :
    Window.Report x (flow ds q) (time m ds.length) := by
  rw [← h.openKey.2]
  exact Window.late h.east.blank (by have := h.le;unfold horizon;omega) h.openKey.1

end Rule30.Two.Feedback.Five.Watch.Wire
