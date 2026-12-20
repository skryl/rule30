import Rule30.GridRevisitPatchBlock

/-!
The complete two-pin program and its release gate occur on every
return of the same finite patch. The fresh register is strictly
west of this entire patch at launch and advances once per return.
The alignment depends on patch width, not the program's result.
-/
namespace Rule30.Grid.Revisit.Meter.Board
open Ruler (frame)
open Quart (Job State)
open Quart.Finite (legal)
open Arithmetic (Tape)

def turn (a : Nat) (qs : List Job) (w : Bits) := Patch.period (left a qs w) 8
def phase (qs : List Job) (w : Bits) (s : State) := start qs w+17*delay qs w s+12
def port (qs : List Job) (w : Bits) : Int := place w-↑(start qs w)-5

theorem source (a : Nat) (qs : List Job) (w : Bits) (s : State) :
    Patch (row a qs w s) (left a qs w) 8 := by
  refine ⟨fun _ l => exterior _ _ _ _ _ (Or.inl l),
    fun _ l => exterior _ _ _ _ _ (Or.inr (by omega)),?_⟩
  rw [row,if_neg (by unfold left place floor;omega),ideal,Quart.Raw.seed,if_neg (by decide),
      if_pos (by decide)]
  exact (by decide : ∀s : State,(Quart.Raw.bits s).testBit 8=true) s

theorem engine (a : Nat) (qs : List Job) (w : Bits) (s : State) :
    Patch.Clock (row a qs w s) (left a qs w) 8 (turn a qs w) := (source a qs w s).clock

variable {x : Row} {a : Nat} {qs : List Job} {w : Bits} {s : State}

theorem releases (h : legal s qs) (a : Nat) (w : Bits) :
    frame (row a qs w s) (phase qs w s) (port qs w)=gate (low (a+delay qs w s)) true := by
  have g := (active h a w (Nat.le_refl (delay qs w s))).2.2.2
  rw [decide_eq_true (by rfl : delay qs w s=delay qs w s),reading,meter,frame,
      HiddenTile.Fir.view_run,←run_add,HiddenTile.Fir.view] at g
  rw [frame,show port qs w+↑(phase qs w s)=place w+(-5+↑(17*delay qs w s+12:Nat)) by
    unfold port phase;omega,phase,Nat.add_assoc]
  exact g

theorem replay (p : ∀j, left a qs w≤j → x j=row a qs w s j)
    (k t : Nat) (j : Int) (l : left a qs w≤j) :
    frame x (turn a qs w*k+t) j=frame (row a qs w s) t j := by
  rw [Ruler.same p _ _ l]
  exact (engine _ _ _ _).returns _ _ _ l

theorem recurring (h : legal s qs) (a : Nat) (w : Bits) (k : Nat) :
    frame (row a qs w s) (turn a qs w*k+phase qs w s) (port qs w)=
      gate (low (a+delay qs w s)) true := by
  rw [(engine _ _ _ _).returns _ _ _ (by unfold left port floor;omega),releases h]

theorem simultaneous (h : legal s qs) (a : Nat) (w : Bits) (m : Nat) (data : Tape) :
    let c := engine a qs w s
    ∃k, k<2^m ∧ ∀d,
      let t := turn a qs w*(k+2^m*d)+phase qs w s
      frame (row a qs w s) t (port qs w)=gate (low (a+delay qs w s)) true ∧
      ∀i,i<m → frame (row a qs w s) t (c.ray i)=data i := by
  obtain ⟨k,b,q⟩ := (engine a qs w s).words (phase qs w s) m data
  exact ⟨k,b,fun d => ⟨recurring h _ _ _,q d⟩⟩

theorem independent (h : legal s qs) (a : Nat) (w : Bits) (m : Nat) (data : Tape) (y : Row) :
    let c := engine a qs w s
    let z := c.load m data y
    (∀k, frame z (turn a qs w*k+phase qs w s) (port qs w)=
      gate (low (a+delay qs w s)) true) ∧
    frame z (turn a qs w) (c.ray m)=(y (c.ray m) ^^ c.control m data) ∧
    c.HasCode m (c.next data) (frame z (turn a qs w)) := by
  let c := engine a qs w s
  have p := c.loaded m data y
  refine ⟨fun k => ?_,?_,c.closes p⟩
  · rw [replay (c.patch m data y) _ _ _ (by unfold left port floor;omega),releases h]
  rw [c.executes p,c.unchanged _ _ _ _ (by omega)]

end Rule30.Grid.Revisit.Meter.Board
