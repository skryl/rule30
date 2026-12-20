import Rule30.BobbinRelayRailRecountGate
import Rule30.BobbinRelayRailCountCompare

/-!
A uniform initial encoder for programs that mix counting, testing,
spending and NOR feedback. A finite circuit is specified by raw
prefixes and the known scan arrivals at its cuts.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Recount
open RingScan Carry Shadow.Control
set_option Elab.async false

inductive Pipe where
  | endP
  | head (x : Tape) (w : Nat) (rest : Pipe)
  | delay (t : Trace) (rest : Pipe)

namespace Pipe

def encode : Pipe → Tape → Tape
  | endP,s => s
  | head x w r,s => Rec.concat x w (encode r s)
  | delay t r,s => fillTrace t (encode r s)

def width : Pipe → Nat
  | endP => 0
  | head _ w r => w+width r
  | delay _ r => width r

def depth : Pipe → Nat
  | endP => 0
  | head _ _ r => depth r
  | delay t r => t.length+depth r

theorem before {x y : Tape} {n : Nat} (h : ∀ i<n,x i=y i) (r : Pipe) :
    ∀ i<r.width+n,r.encode x i=r.encode y i := by
  induction r with
  | endP => simpa [encode,width] using h
  | head x w r ih =>
    intro i l;rw [width] at l
    simp only [encode,Rec.concat]
    split
    · rfl
    exact ih _ (by omega)
  | delay t r ih => exact fillLocalMany ih t

theorem after (r : Pipe) (s : Tape) (i : Nat) (l : 2*r.depth≤i) :
    r.encode s (r.width+i)=steps s r.depth i := by
  induction r generalizing i with
  | endP => simp [encode,width,steps,depth]
  | head x w r ih =>
    rw [encode,width,Rec.concat,if_neg (by omega),show w+r.width+i-w=r.width+i by omega]
    exact ih _ l
  | delay t r ih =>
    rw [depth] at l
    rw [encode,width,depth,farFill _ _ _ (by omega),Nat.add_comm t.length,steps_add]
    exact shifted (m:=2*r.depth) ih _ _ (by omega)

end Pipe

inductive Op where
  | load (b : Bool)
  | test
  | debit
  | feedback (b : Bool)
  deriving DecidableEq, Repr

namespace Op
open Pipe

def probeCode (b : Bool) :=
  Pipe.delay (start8 true) (head (port b) 4 (head wave28 28 endP))

def code : Op → Pipe
  | .load b => head wave28 28 (probeCode b)
  | .test => probeCode true
  | .debit => Pipe.delay (start8 true) (head high 4 endP)
  | .feedback b => Pipe.delay firstFive (head Dispatch.plate 15 (Pipe.delay (trits endCode)
      (head (mask b) 36 (Pipe.delay (trits boundary)
        (head (0xe : Nat).testBit 6 (head wave28 28 endP))))))

def execute (k : Nat) : Op → Nat
  | .load b => select k b
  | .test => k
  | .debit => k-1
  | .feedback b => nor (positive k) b

def legal (k : Nat) (o : Op) := o=.debit → 0<k

theorem cost (o : Op) :
    4≤o.code.width ∧ o.code.width≤85 ∧ 8≤o.code.depth ∧ o.code.depth≤11 := by
  cases o with
  | load b | feedback b => cases b <;> decide
  | _ => decide

theorem run {x s : Tape} {n k : Nat} (o : Op) (h : Ready x n k (o.code.encode s))
    (g : legal k o) :
    Ready (passes x o.code.depth) (n+o.code.width) (execute k o) s := by
  cases o with
  | load b => exact (choose (b:=b) h).2
  | test => exact (measure h).2
  | debit =>
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl _ (g rfl))
    | succ k => exact consume (k:=k) h
  | feedback b => exact Recount.execute (b:=b) h

end Op
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Recount
