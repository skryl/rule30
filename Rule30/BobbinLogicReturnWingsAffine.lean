import Rule30.BobbinLogicReturnWingsLive
import Rule30.BobbinLogicTailTrioEnd

/-! A live Wings branch scales its preserved operand, adds a constant
and hands the result to a low-digit instruction. The first branch
selects the affine map, the next program and hence the second test.
All code is installed before either counter is supplied. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Live
open HiddenTile.Ivy.Fifo (Word line)
open Drift (Sends)
open Action (rep)
open Tail
set_option Elab.async false

def path (o : Factor.Op) := Factor.clock o.scale ++ Trio.grow
def command (o : Factor.Op) (w : Tape) : State :=
  ⟨1,Drift.convert (1::path o) (path o ++ [0]) (rep Trio.unit o.add ++ w)⟩

theorem scale (o : Factor.Op) :
    Sends (1::path o) [2] (1::path o) (rep Trio.unit (Factor.value o.scale)) := by
  have a : Sends [1] [2] [1] [2] := ⟨rfl,rfl⟩
  exact a.thenRun (Trio.Branch.through (some o))

theorem evaluate (o : Factor.Op) (n : Nat) (w : Tape) :
    turns (load (command o w) n) (1::path o).length=Trio.board w (Factor.eval o n) := by
  have h := Sends.join (Scale.copies (scale o) n)
    (Drift.realizes (1::path o) (path o ++ [0]) (rep Trio.unit o.add ++ w) (by simp))
  have g := Scale.closes (a:=(load (command o w) n).ones) (i:=1::path o) (p:=1) (q:=0)
    (by rw [load,command,Reel.ticks];simp only [h.1,List.cons_append])
  rw [Trio.board,Factor.eval,rep.add,rep.mul,List.append_assoc]
  exact g.trans (congrArg (State.mk 0) h.2)

def emit (d : Bool → Factor.Op) (f : Bool → Tape) (b : Bool) := command (d b) (f b)
def handoff (k : Nat) (d : Bool → Factor.Op) (b : Bool) := time k + (1::path (d b)).length
def result (k m : Nat) (d : Bool → Factor.Op) (b : Bool) :=
  Factor.eval (d b) (amount k m b)

variable {k n : Nat} {b : Bool}

theorem compute (h : Hits k n b) (m : Nat) (d : Bool → Factor.Op) (f : Bool → Tape) :
    turns (scan 0 (input k m n (emit d f))) (handoff k d b) =
      Trio.board (f b) (result k m d b) := by
  rw [handoff,turns.add,selected h,emit,evaluate]
  rfl

/-- Both tests run on generated data. The second test preserves the quotient
and may act on it with a different operation for each of six addresses. -/
theorem twoTests (h : Hits k n b) (m : Nat) (d : Bool → Factor.Op)
    (next : Bool → Trio.Code) (f : Bool → Trio.Site → Tape)
    (i : Trio.Site) (u : Nat) (e : result k m d b=5*u+Trio.digit i) :
    let w := input k m n (emit d fun a => Trio.install (next a) (f a))
    read w (stamp w (handoff k d b+Trio.duration (next b)))=
      Trio.board (f b i) (Factor.eval (next b i) u) := by
  dsimp only
  rw [Fifo.exact,turns.add,compute h,e,Trio.call]

open Tail.Trio.Branch (Code Ends compile)
variable {σ : Type} {D : σ → Code} {N : σ → Trio.Site → σ} {T : σ → Trio.Site → Bool}

/-- Any supported finite-depth Trio computation can now consume the
preserved amount. The clock and program depth are still prescribed. -/
theorem halt (h : Hits k n b) (m : Nat) (d : Bool → Factor.Op) (s : Bool → σ)
    (budget : Nat) {v : Bool}
    (e : Ends D N T budget (s b) (result k m d b) v) :
    (∃t,line source (input k m n (emit d fun a => compile D N T budget (s a))) t=[])
      ↔ v=true := by
  have g := Trio.Branch.halts e
  rw [Fifo.halt,Trio.tape,Energy.install] at g
  rw [Fifo.halt,Depth.drop _ (handoff k d b),compute h]
  exact g

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Live
