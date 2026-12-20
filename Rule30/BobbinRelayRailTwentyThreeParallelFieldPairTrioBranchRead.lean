import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioBranchPhysical

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The branch-input pin also encodes the full positive count as
a delay. One raw bit settles the zero predicate immediately.
The grid spaced by 48 ticks first departs from the supplied
command bit at the true count, including inside indefinite idle.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

set_option maxHeartbeats 250000
namespace Branch
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet (fence)

private theorem first (k : Nat) (s : Tape) : fillTrace (stack k) s 0=s 0 := by
  have e := Five.Lever.Fast.front k (fillTrace (stack k) s)
  rw [reserve,Repeat.unpacked] at e
  exact e.symm

theorem later (hn : 2≤n) (h : Words.Stored x n i) (d : drop x n=Echo.delay s)
    (l : j≤i) :
    steps x (216+48*j) (n+278)=(s 0 ^^ decide (j=i)) := by
  have e : stack (4*i)=stack (4*(i-j))++stack (4*j) := by
    rw [stack,stack,stack,←append_train,show 4*(i-j)+4*j=4*i by omega]
  rw [Words.Stored,e,List.reverse_append,List.append_assoc] at h
  obtain ⟨p,q⟩ := Live.split h
  rw [At,stack,train_size,show 12*(4*j)=48*j by omega] at p
  rw [stack,train_size,show 12*(4*j)=48*j by omega] at q
  let t := fillTrace (stack 18) (fillTrace (stack (4*j)) (reserve 18 s))
  have a : t 0=s 0 := by
    rw [show t=fillTrace (stack 18) (fillTrace (stack (4*j)) (reserve 18 s)) from rfl,
      first,first,Five.Lever.Fast.front]
  have z : drop (steps x (48*j)) n=Echo.delay t := by
    rw [Repeat.before,p,d,Echo.delay,Echo.delay,←show stack (4*j)=Twin.train history [] (4*j) from rfl,
      shiftStock,show reserve 18 t=fillTrace (stack (4*j)) (reserve 18 s) from Repeat.unpacked _ _]
  rw [Nat.add_comm,steps_add]
  cases m : i-j with
  | zero =>
    rw [m] at q
    have u := congrFun (Echo.under hn (show Future _ _ fence from q) z).2 0
    rw [drop,Nat.add_zero,Words.complement,a] at u
    simpa [show j=i by omega] using u
  | succ k =>
    rw [m] at q
    have u := congrFun (Echo.active hn q z).2 0
    rw [drop,Nat.add_zero,a] at u
    simpa [show j≠i by omega] using u

variable {N : Nat} {a : Op N} {v w : List (Op N)}

theorem signalLater (hn : 2≤n) (h : Words.Stored x n i) (d : drop x n=pack (v++a::w) s)
    (l : legal (v++a::w) i) (z : j≤result v i) :
    steps x (ticks N*v.length+(216+48*j)) (n+cells N*v.length+278)=
      (a.test ^^ decide (j=result v i)) := by
  rw [append] at d
  rw [legal_append] at l
  obtain ⟨p,q⟩ := execute hn h d l.1
  rw [pack,Op.stock,Recover.inspect,Echo.Switch.load] at q
  have f := later (by omega) p q z
  have b (s : Tape) : Echo.Switch.data a.test s 0=a.test := by cases a.test <;> rfl
  rw [b] at f
  rw [steps_add]
  exact f

theorem read (l : legal (v++a::w) i) (z : j≤result v i) :
    let t := time i v+(216+48*j)
    let r := place i v+278
    Rule30.run (install i (v++a::w)) t (site i (v++a::w) t r)=
      (a.test ^^ decide (j=result v i)) := by
  obtain ⟨h,d⟩ := beginRun i (pack (v++a::w) Echo.stock)
  dsimp only
  rw [physical,time,board,Nat.add_assoc,steps_add _ (start i)]
  exact signalLater (by unfold port;omega) h d l z

theorem readIdle (l : legal v i) (k : Nat) (z : j≤result v i) :
    let t := time i v+408*k+(216+48*j)
    let r := place i v+632*k+278
    Rule30.run (install i v) t (site i v t r)=decide (j=result v i) := by
  obtain ⟨h,d⟩ := finish l
  obtain ⟨p,q,_⟩ := idle (by unfold place port;omega) h d k
  have f := later (by unfold place port;omega) p (q.trans Echo.panel) z
  rw [show Echo.afterTest 0=false from rfl,Bool.false_xor] at f
  dsimp only
  rw [physical,Nat.add_assoc,steps_add _ (time i v),steps_add _ (408*k)]
  exact f

end Branch

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
