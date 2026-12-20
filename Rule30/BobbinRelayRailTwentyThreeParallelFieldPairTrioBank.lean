import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoSwitchRecover

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A common 672-tick instruction for every nonnegative count.
With the switch low it preserves the count. With the switch
high it leaves one credit and records positivity in M.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Recover
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet (fence)
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (gathered)

def bank (s : Tape) := prefixTape route (reserve 22 s)

theorem bankLow (hn : 2≤n) (h : Future x n (digits "202121212")) (d : drop x n=bank s) :
    Running (steps x 264) (n+426) 4 false ∧ drop (steps x 264) (n+426)=s := by
  obtain ⟨g,q⟩ := packet released hn ⟨h⟩ d
  have a : Running x (n+426) (22+4) false := ⟨g,q⟩
  have e : drop x (n+426)=reserve 22 s := Field.endStock d
  have l : trace (steps x 264) (n+426) 264=stack 22 := a.pulses.split.1
  exact ⟨a.delay,by rw [Repeat.before,l,e,reserve,Repeat.packed]⟩

theorem bankHigh (hn : 2≤n) (h : Future x n ((stack i).reverse++fence))
    (d : drop x n=bank s) :
    Running (steps x 264) (n+426) i true ∧ drop (steps x 264) (n+426)=s := by
  obtain ⟨p,u⟩ := Live.split h
  rw [At,stack,train_size] at p
  rw [stack,train_size] at u
  have y : Running x n i false := by
    refine ⟨p,⟨?_⟩⟩
    rw [show fence=Field.register false++fence.drop 11 by rfl] at u
    apply gathered
    intro j l
    have e := Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.sample u (t:=j) (by simp;omega)
    rw [List.getElem_append_left l] at e
    exact e
  have a : Meter.State x n i (false,false) := ⟨y.pulses,y.mark⟩
  have q := a.through (q:=(false,true)) waiting hn d
  rw [show Field.width route=426 from rfl,Nat.add_comm i] at q
  have e : drop x (n+426)=reserve 22 s := Field.endStock d
  have l : trace (steps x 264) (n+426) 264=stack 22 := q.initial.split.1
  exact ⟨⟨q.delay.initial,q.delay.launch⟩,by rw [Repeat.before,l,e,reserve,Repeat.packed]⟩

def inspect (b : Bool) (s : Tape) := Echo.Switch.load b (bank s)
def left (b : Bool) (i : Nat) := if b then 1 else i
def signal (b : Bool) (i : Nat) := (!b || decide (0<i))

theorem acquire (hn : 2≤n) (h : Words.Stored x n i) (d : drop x n=inspect b s) :
    steps x 216 (n+278)=(b ^^ decide (i=0)) ∧
    Running (steps x 672) (n+1058) (4*left b i) (signal b i) ∧
    drop (steps x 672) (n+1058)=s := by
  rw [inspect] at d
  refine ⟨Echo.Switch.pin hn h d,?_⟩
  obtain ⟨q,a⟩ := Echo.Switch.run hn h d
  rw [show 672=408+264 from rfl,steps_add,show n+1058=n+632+426 by omega]
  cases b with
  | false => exact bankHigh (by omega) (i:=4*i) q a
  | true =>
    cases i with
    | zero => exact bankLow (by omega) q a
    | succ i =>
      rw [show Echo.Switch.result true (i+1)=(stack 4).reverse++fence by
          simp only [Echo.Switch.result,Echo.Switch.number,Echo.Switch.mode,if_true,
            Nat.min_eq_right (show 1≤i+1 by omega)];rfl] at q
      rw [signal,decide_eq_true (by omega : 0<i+1)]
      exact bankHigh (by omega) q a

end Recover

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
