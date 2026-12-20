import Rule30.BobbinRelayRailFifteenBranchPickFlipReset
import Rule30.BobbinRelayRailCountFeed

/-!
An instruction stream interleaving all 36 signed unit tables and
the zero-test reset. The input to a later instruction is exactly
the earlier output profile. Every record can precede an arbitrary
common tape, even if the next instruction is of a different type.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Reset
open RingScan Carry Shadow.Control Counter
open Machine (Store Table)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

inductive Order where
  | change (t : Table)
  | test

def pulses : Nat → Trace
  | 0 => []
  | j+1 => Pick.pulse++pulses j

theorem lengths (j : Nat) : (pulses j).length=15*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pulses,List.length_append,ih,show Pick.pulse.length=15 by rfl]
    omega

theorem includePulses (b : Bool) (i j : Nat) : line b (i+j)=pulses j++line b i := by
  induction j with
  | zero => rfl
  | succ j ih => rw [←Nat.add_assoc,line,pulses,ih,List.append_assoc]

namespace Order

def apply : Order → Store → Store
  | change t,v => Machine.next t v
  | test,v => (v.2==0,0)

def ok : Order → Store → Prop
  | change t,v => 0<Machine.amount t v
  | test,_ => True

def width : Order → Nat
  | change _ => 4585
  | test => 104

def cost : Order → Nat
  | change _ => 465
  | test => 4

def plate : Order → Tape → Tape
  | change t,s => Rec.concat (Machine.record t) 4585 (fillTrace (pulses 31) s)
  | test,s => stock s

theorem span (a : Order) : 0<a.cost ∧ a.cost+100≤a.width := by cases a <;> simp [cost,width]

theorem count (a : Order) (v : Store) : (a.apply v).2≤v.2+1 := by
  cases a with
  | test => exact Nat.zero_le _
  | change t =>
    have := (t v.1).2.isLt
    simp only [apply,Machine.next,Machine.amount]
    omega

variable {x s : Tape} {n : Nat} {v : Store}

theorem run (a : Order) (h : At x n (line v.1 v.2)) (r : drop x n=a.plate s) (l : a.ok v) :
    At (passes x a.cost) (n+a.width) (line (a.apply v).1 (a.apply v).2) ∧
    drop (passes x a.cost) (n+a.width)=s := by
  cases a with
  | test => exact restart h r
  | change t =>
    have w : Window x n 4585 (Machine.record t) := fun _ hj => (congrFun r _).trans (if_pos hj)
    have g := Machine.grow h w
    have e : v.2+30+(t v.1).2.val=(Machine.next t v).2+31 := by
      change 0<Machine.amount t v at l
      simp only [Machine.next,Machine.amount] at *
      omega
    rw [e,includePulses] at g
    have u := g.take
    have m : (pulses 31).length=465 := lengths 31
    rw [m] at u
    refine ⟨u.2,?_⟩
    exact restore (pulses 31) u.1 (by rw [Rec.split,r,plate,width,Rec.tail])

end Order

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Reset
