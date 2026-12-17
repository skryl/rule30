import Rule30.PentaParityAction

/-! One local rule for every group of the stream. The center is
one cell east of the literal. At age two there are three copies.
At age three a retained zero and a retained one have separate
sites. The outgoing length phase is present at age six. -/
namespace Rule30.TrackRibbon
open Packet (Has evolve)
open Watched.Control.Seven.Edge.Sound.RelayGate.Fold (holds on)
open Rule30.Two.Feedback.Control.Dense (shielded)
open Rule30.Two.Feedback.Five (State code packet Live commands)
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

def sample (r : Row) : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool :=
  (r (-1), r 4, run r 1 (-1), run r 2 (-1), run r 2 0, run r 2 1,
    run r 3 1, run r 3 (-1), run r 6 0)

def shown (a p : Bool) := (a,p,!a,a,a,a,!a && !p,a,!(p ^^ a))
def localData (a : Bool) (s : State) := Plan.Packed.join 1 19 (code a) (packet s)

variable {s : State} {a : Bool} {x y : Row} {u : List Bool}

theorem covered (h : Live x (a::u) y s) : Has x (-19) 27 (localData a s) := by
  have f := Rule30.Two.Feedback.Five.safe a
  rw [commands,List.all_cons,Bool.and_eq_true] at f
  have w := h.base
  unfold Rule30.Two.Feedback.Five.load Rule30.Two.Feedback.Five.slot commands at w
  rw [Rule30.Two.Feedback.Control.Dense.load] at w
  have d := (Routing.Op.readied (shielded f.1) w).1
  exact (show Has x (-19) 19 (code a) from d).append h.data

private def record (k : Nat) :=
  (k.testBit 18,k.testBit 23,(evolve k 1).testBit 17,(evolve k 2).testBit 16,
    (evolve k 2).testBit 17,(evolve k 2).testBit 18,(evolve k 3).testBit 17,
    (evolve k 3).testBit 15,(evolve k 6).testBit 13)

private theorem outputs (a : Bool) (s : State) (l : holds true s=true) :
    record (localData a s)=shown a (on true s) := by
  cases a <;> revert l s <;> decide +kernel

theorem gate (h : Live x (a::u) y s) (l : holds true s=true) :
    sample x=shown a (on true s) := by
  have k := covered h
  have p := k.after (m:=25) 1 (by decide)
  have q := k.after (m:=23) 2 (by decide)
  have r := k.after (m:=21) 3 (by decide)
  have t := k.after (m:=15) 6 (by decide)
  rw [←outputs a s l,record,k 18 (by decide),k 23 (by decide),p 17 (by decide),
    q 16 (by decide),q 17 (by decide),q 18 (by decide),r 17 (by decide),r 15 (by decide),
    t 13 (by decide)]
  rfl

end Rule30.TrackRibbon
