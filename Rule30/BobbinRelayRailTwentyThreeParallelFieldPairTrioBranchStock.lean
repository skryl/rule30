import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioBranchRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The common 632-cell idle field absorbs the startup history of
any legal finite program. This gives a literal periodic exterior
whose cutoff depends on the size and initial count only.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Branch
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane

variable {N : Nat} {v : List (Op N)}

def raw (i : Nat) (s : Tape) :=
  Machine.Fixed.supply (4*i) false (reserve (2*(4*i)) (Reset.setup s))
def start (i : Nat) := 96*i+240
def port (i : Nat) := 370+224*i

theorem beginRun (i : Nat) (s : Tape) :
    Words.Stored (steps (raw i s) (start i)) (port i) i ∧
    drop (steps (raw i s) (start i)) (port i)=s := by
  obtain ⟨h,d⟩ := Machine.Fixed.launch (4*i) false (Reset.setup s)
  have q := Reset.convert (by omega) h d
  rw [Machine.Fixed.load,←steps_add,show 12*(2*(4*i))+240=start i by unfold start;omega,
    show 16+56*(4*i)+354=port i by unfold port;omega] at q
  exact q

def board (i : Nat) (v : List (Op N)) := raw i (pack v Echo.stock)
def time (i : Nat) (v : List (Op N)) := start i+ticks N*v.length
def place (i : Nat) (v : List (Op N)) := port i+cells N*v.length

theorem finish (l : legal v i) :
    Words.Stored (steps (board i v) (time i v)) (place i v) (result v i) ∧
    drop (steps (board i v) (time i v)) (place i v)=Echo.stock := by
  obtain ⟨h,d⟩ := beginRun i (pack v Echo.stock)
  rw [time,steps_add]
  exact execute (by unfold port;omega) h d l

private def repeatStock : Nat → List Bool
  | 0 => []
  | k+1 => Echo.program++repeatStock k

private theorem copies (k : Nat) :
    Echo.stock=prefixTape (repeatStock k) Echo.stock ∧
    Field.width (repeatStock k)=632*k ∧ 12*k≤(repeatStock k).length := by
  induction k with
  | zero => exact ⟨rfl,rfl,by decide⟩
  | succ k ih =>
    rw [repeatStock,Field.pack,Field.count,List.length_append,Echo.span,
      show Echo.program.length=37 from rfl,←ih.1,ih.2.1]
    exact ⟨Echo.copies,by omega,by omega⟩

theorem wash (d : drop (steps x (12*k)) n=Echo.stock) :
    drop x (n+632*k)=Echo.stock := by
  rw [Repeat.before] at d
  let u := trace (steps x (12*k)) n (12*k)
  have l : u.length=12*k := by
    have sz (x : Tape) (j : Nat) : (trace x n j).length=j := by
      induction j generalizing x with
      | zero => rfl
      | succ j ih => rw [trace,List.length_cons,ih]
    exact sz _ _
  have e : drop x n=Repeat.unscan u (prefixTape (repeatStock k) Echo.stock) := by
    rw [←(copies k).1,←d]
    exact (Repeat.unpacked _ _).symm
  have z : drop x (n+632*k)=drop (drop x n) (632*k) := by
    funext q
    simp only [drop,Nat.add_assoc]
  rw [z,e,←(copies k).2.1,Five.washAny _ _ _ k l (by rw [l];exact (copies k).2.2)]
  exact Echo.fixed Echo.stable k

def reserveSize (i : Nat) (v : List (Op N)) := 8*i+20+(168+116*N)*v.length
def limit (i : Nat) (v : List (Op N)) := place i v+632*reserveSize i v

theorem tail (l : legal v i) : drop (board i v) (limit i v)=Echo.stock := by
  have e : time i v=12*reserveSize i v := by
    rw [time,start,reserveSize,(geometry N).1,Nat.mul_add 12 _ (_*_),←Nat.mul_assoc,
      show 12*(168+116*N)=2016+1392*N by omega]
    omega
  have d := (finish l).2
  rw [e] at d
  exact wash d

end Branch

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
