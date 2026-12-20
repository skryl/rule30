import Rule30.GridRevisitPhaseForkWakeSubtractSingle
import Rule30.LampStopBorrowDrumBoard

/-!
Start an arbitrary infinite diagonal input tape after a delayed command.
Both command values use precisely the same western tape. Translation
makes the exposed diagonal intercept independent of the launch time.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Stream
open LampStop.Borrow
open LampStop.Octave.Half.Band (Idle)
open Diagonal (Tape)
open Diagonal.Packets (readAt)
open Ruler (frame)
open HiddenTile (Strip)
open TrackSpool.Quotient.Delay
open Loop (port due)
set_option maxHeartbeats 2500000

def date (k : Nat) := 55332+36720*k
def target (u : Tape) := Time.west (Drum.western port u) port
def west (k : Nat) (u : Tape) :=
  rewind idleClock (due k) (rewind First.pad.guide 14 (target u))
def native (k : Nat) (u : Tape) (c : Bool) : Row := fun i =>
  if i<port then west k u (port-1-i).toNat else Loop.program k c 0 i
def offset (j : Int) (k : Nat) := port+2*↑(date k)-j
def load (j : Int) (k : Nat) (u : Tape) (c : Bool) : Row := fun i =>
  native k u c (i+offset j k)

theorem incoming (k : Nat) (u : Tape) (c : Bool) : Loop.Incoming (native k u c) k c 0 := by
  refine (Loop.incoming k c 0).congr ?_
  intro i l
  rw [native,if_neg (by omega)]

theorem initial (k : Nat) (u : Tape) (c : Bool) :
    Time.west (native k u c) port=west k u := by
  funext i
  rw [Time.west,native,if_pos (by omega),show (port-1-(port-1-↑i)).toNat=i by omega]

theorem reached (k : Nat) (u : Tape) (c : Bool) :
    let y := frame (native k u c) (date k)
    Time.west y port=target u ∧ Strip y port 6 (First.pad.out c) := by
  have h := incoming k u c
  have g : Idle idleClock (native k u c) port (due k) := h.2.1
  have z := h.2.2
  rw [Nat.sub_zero] at z
  have s : Strip (frame (native k u c) (due k)) First.pad.ray
      (First.pad.width+Table.size false c c) (First.pad.advance c 0) := by
    simpa only [First.pad,Pad.ray,Int.natCast_zero,Int.sub_zero,Nat.zero_add,
      Pad.advance,Nat.pow_zero,Nat.one_mul,Nat.add_zero] using z
  obtain ⟨f,b⟩ := First.pad.fly First.valid s
  dsimp only
  rw [show date k=due k+14 by unfold date due;omega,Ruler.add]
  refine ⟨?_,b⟩
  change Idle First.pad.guide (frame (native k u c) (due k)) port 14 at f
  rw [physical f,physical g,initial,west,recover,recover]

theorem contact (k : Nat) (u : Tape) (c : Bool) :
    let y := frame (native k u c) (date k)
    (∀n,readAt y (port-1) n=u n) ∧ readAt y (port+1) 0=(false,c) := by
  obtain ⟨a,b⟩ := reached k u c
  dsimp only
  constructor
  · intro n
    have e (i : Int) (l : i+n<port) :
        run (frame (native k u c) (date k)) n i=run (Drum.western port u) n i := by
      apply light_cone
      intro q _ h
      have f := congrFun a (port-1-q).toNat
      rw [Time.west,target,Time.west,show port-1-↑(port-1-q).toNat=q by omega] at f
      exact f
    rw [←Drum.west_read port u,readAt,readAt,e _ (by omega),e _ (by omega)]
  have r := b 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at r
  rw [readAt,run,Int.natCast_zero,Int.sub_zero,show port+1-1=port by omega]
  exact Prod.ext (r.trans (by cases c <;> decide +kernel))
    ((b 1 (by decide)).trans (by cases c <;> decide +kernel))

theorem shift (x : Row) (t : Nat) (r i : Int) :
    run (fun a => x (a+r)) t i=run x t (i+r) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
      show i-1+r=i+r-1 by omega,show i+1+r=i+r+1 by omega]

theorem translated (j : Int) (k : Nat) (u : Tape) (c : Bool) (r : Int) (n : Nat) :
    readAt (load j k u c) (j+r) (date k+n)=readAt (frame (native k u c) (date k)) (port+r) n := by
  unfold load
  rw [readAt,readAt,shift,shift,later,later,offset]
  congr 2 <;> omega

theorem read (j : Int) (k : Nat) (u : Tape) (c : Bool) :
    (∀n,readAt (load j k u c) (j-1) (date k+n)=u n) ∧
    readAt (load j k u c) (j+1) (date k)=(false,c) := by
  obtain ⟨a,b⟩ := contact k u c
  constructor
  · intro n
    rw [show j-1=j+(-1) by omega,translated,show port+(-1)=port-1 by omega,a]
  exact (translated j k u c 1 0).trans b

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Stream
