import Rule30.TrackSpoolQuotientFieldRays
import Rule30.TrackSpoolQuotientFieldOperand

/-!
Within each fresh address, the ordinary line exposes an operand,
the result of XOR with the generated program bit, and a gate with a
clear right neighbor. All three signals are individual physical cells.
Their physical location advances east by one site per tick.
-/
namespace Rule30.TrackSpool.Quotient.Field
open LampStop.Octave (Op)
open Ruler (frame)
open Transit.Front (Rays)

abbrev Clock := Nat → Nat

def index (d : Nat) := 2387-d%2388
def wait (d : Nat) (a : Clock) := 1776*(d/2388)+a (index d)

theorem inside (d : Nat) : index d<2388 := by unfold index;omega

theorem atSite (n d : Nat) :
    site n d+↑(age n+1776*(d/2388):Nat) =
      exit n-612*↑(d/2388:Nat)-2388+↑(index d) := by
  unfold site age span exit index
  omega

theorem local_cell (x : Row) (n d : Nat) (a : Clock) (r : Int) :
    frame (stage x n) (wait d a) (site n d+r) =
    frame (run x (age n+1776*(d/2388))) (a (index d))
      (exit n-612*↑(d/2388:Nat)-2388+↑(index d)+r) := by
  have := atSite n d
  rw [stage,←Ruler.add,wait,←Nat.add_assoc,frame,run_add,frame]
  congr 1
  omega

theorem initial (q : Fin 8) (v : List Op) (d : Nat) :
    let z := stage (board q v) v.length
    frame z (wait d operand) (site v.length d)=false ∧
    frame z (wait d signal) (site v.length d)=bit q v ∧
    frame z (wait d gate) (site v.length d+1)=false := by
  have e := train q v (d/2388)
  have u := raw e _ (inside d)
  obtain ⟨s,t⟩ := ray e _ (inside d)
  have a := local_cell (board q v) v.length d operand 0
  have b := local_cell (board q v) v.length d signal 0
  simp only [Int.add_zero] at a b
  exact ⟨a.trans u,b.trans s,(local_cell _ _ _ _ _).trans t⟩

structure Port where
  n : Nat
  i : Nat
  d : Nat

def port (x : Row) (n i : Nat) : Port := ⟨n,i,tap (stage x n) n i⟩

namespace Port
variable (p : Port)

def period := spacing p.n p.i
def ray := site p.n p.d
def tick (m : Nat) (a : Clock) := age p.n+(p.period*m+wait p.d a)
def loc (m : Nat) (a : Clock) := p.ray+↑(p.tick m a)
def read (x : Row) (m : Nat) (a : Clock) := run x (p.tick m a) (p.loc m a)

theorem date (x : Row) (m : Nat) (a : Clock) :
    p.read x m a=frame (stage x p.n) (wait p.d a+p.period*m) p.ray := by
  rw [read,loc,stage,←Ruler.add,frame,Nat.add_comm (wait p.d a)]
  rfl

theorem ordered (m : Nat) :
    p.tick m operand<p.tick m signal ∧
    p.tick m signal≤p.tick m gate ∧ p.tick m gate<p.tick (m+1) operand := by
  have r := (operand_low _ (inside p.d) false).1
  have s := bounds _ (inside p.d)
  have a : 1788<p.period := long ..
  rw [tick,tick,tick,tick,Nat.mul_succ]
  unfold wait
  unfold signal at *
  omega

end Port

def parity (m : Nat) := decide (m%2=1)

theorem alternate {z : Row} {p : Nat} {r : Nat → Int} (h : Rays z p r) (i t m : Nat) :
    frame z (t+p*2^i*m) (r i)=(frame z t (r i) ^^ parity m) := by
  induction m with
  | zero => simp [parity]
  | succ m ih =>
    have f : parity (m+1)=(!parity m) := by
      exact Bool.eq_iff_iff.mpr (by simp [parity];omega)
    rw [Nat.mul_succ,←Nat.add_assoc,h.flip,ih,f]
    cases frame z t (r i) <;> cases parity m <;> rfl

structure Stream (x : Row) (p : Port) (b : Bool) : Prop where
  input : ∀m,p.read x m operand=parity m
  output : ∀m,p.read x m signal=(b ^^ p.read x m operand)
  clear : ∀m,run x (p.tick m gate) (p.loc m gate+1)=false

theorem stream (q : Fin 8) (v : List Op) (i : Nat) :
    let x := board q v
    Stream x (port x v.length i) (bit q v) := by
  let x := board q v
  let n := v.length
  let z := stage x n
  let p := port x n i
  let d := p.d
  obtain ⟨a,b,c⟩ := initial q v d
  have rule (m : Nat) (k : Clock) :
      p.read x m k=(frame z (wait d k) (site n d) ^^ parity m) := by
    rw [Port.date]
    exact alternate (rays q v) i _ _
  refine ⟨fun m => ?_,fun m => ?_,fun m => ?_⟩
  · change p.read x m operand=_
    rw [rule]
    exact congrArg (· ^^ parity m) a |>.trans (Bool.false_xor _)
  · change p.read x m signal=(bit q v ^^ p.read x m operand)
    rw [rule,rule,show frame z (wait d signal) (site n d)=bit q v from b,
      show frame z (wait d operand) (site n d)=false from a,Bool.false_xor]
  have t : frame z (wait d gate+p.period*m) (p.ray+1)=false :=
    ((rays q v).right i (wait d gate) m (j:=position z n i+1) (by change position z n i<position z n i+1;omega)).trans c
  rw [show z=frame x (age n) by rfl,←Ruler.add,frame,Nat.add_comm (wait d gate),
    show p.ray+1+↑(age n+(p.period*m+wait d gate):Nat)=p.loc m gate+1 by
      unfold Port.loc Port.tick;change p.ray+1+↑(age n+(p.period*m+wait d gate):Nat)=
        p.ray+↑(age n+(p.period*m+wait d gate):Nat)+1;omega] at t
  exact t

end Rule30.TrackSpool.Quotient.Field
