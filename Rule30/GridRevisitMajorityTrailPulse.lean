import Rule30.GridRevisitMajorityTrailReset
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowCheck
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicXor

/-!
A physical result of the two newest writes meets a third independent operand. The resulting bit increments a live counter and returns an empty register to the next instruction.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail
variable {x y s : Tape} {n i j k : Nat} {a b c : Carry} {u v w : Trace}

open Field.Pair.Prime
open Field.Pair.Trio (Panel)
variable {r : Word} {z : Bool}

open Field.Pair.Trio.Logic.Store.Flow
open Field.Pair.Trio.Logic
variable {f : Project.Function}

def project (f : Project.Function) (s : Tape) := exit (Project.select f (reserve 14 s))

def conjunction (p : Field.Pair.Bits) := !(p.1 || p.2)

theorem both (a b : Bool) : conjunction (!b, !a && b)=(a && b) := by
  cases a <;> cases b <;> decide

theorem read (hn : 2≤n) (h : Ready x n i r) (d : drop x n=project f s) :
    Running (steps x 324) (n+472) i (f (output (tip r))) ∧ drop (steps x 324) (n+472)=s := by
  obtain ⟨u,v⟩ := handoff hn h d
  obtain ⟨p,q⟩ := transmit (Project.write f _) (by omega) u v
  rw [←steps_add] at p q
  exact ⟨⟨p.pulses,p.mark⟩,q⟩

def act (f : Project.Function) (z : Bool) (s : Tape) :=
  project f (Toggle.setup z (reset s))

theorem respond (hn : 2≤n) (h : Ready x n i r) (d : drop x n=act f z s) :
    Ready (steps x 768) (n+1162) (i+(f (output (tip r)) ^^ z).toNat) 0 ∧
      drop (steps x 768) (n+1162)=s := by
  obtain ⟨u,v⟩ := read hn h d
  obtain ⟨p,q⟩ := Toggle.receive (by omega) u v
  have e := restore (by omega) ⟨p.pulses,p.mark⟩ q
  rw [←steps_add,←steps_add] at e
  exact e

structure Job where
  x : Bool
  y : Bool
  mask : Bool
  deriving DecidableEq, Repr

def Job.bit (j : Job) := (j.x && j.y) ^^ j.mask
def Job.wire (j : Job) (s : Tape) := program [j.x,j.y] (act conjunction j.mask s)

theorem step (hn : 2≤n) (h : Ready x n i r) (job : Job) (d : drop x n=job.wire s) :
    Ready (steps x 864) (n+1314) (i+job.bit.toNat) 0 ∧ drop (steps x 864) (n+1314)=s := by
  obtain ⟨u,v⟩ := execute hn h d
  have e := respond (by omega) u v
  rw [←steps_add,output_pair,both] at e
  exact e

def stream : List Job → Tape → Tape
  | [],s => s
  | a::v,s => a.wire (stream v s)

def total (v : List Job) := (v.map Job.bit).count true

theorem loop {v : List Job} (hn : 2≤n) (h : Ready x n i 0) (d : drop x n=stream v s) :
    let y:=steps x (864*v.length)
    let m:=n+1314*v.length
    Ready y m (i+total v) 0 ∧ drop y m=s := by
  induction v generalizing x n i with
  | nil => exact ⟨h,d⟩
  | cons j v t =>
    obtain ⟨u,p⟩ := step hn h j d
    have e := t (by omega) u p
    dsimp only at e ⊢
    have a : total (j::v)=j.bit.toNat+total v := by
      simp only [total,List.map_cons,List.count_cons]
      cases j.bit <;> simp [Nat.add_comm]
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ 864,steps_add,a,
      show n+1314*(v.length+1)=n+1314+1314*v.length by omega,←Nat.add_assoc i]
    exact e

end Trail

end Rule30.Grid.Revisit.Majority
