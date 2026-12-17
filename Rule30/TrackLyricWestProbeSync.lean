import Rule30.TrackLyricWestProbeSign

/-! Give all inputs of a common size exactly the same capture
length on each command. The actual raw date can still vary with
the program's execution. The decision sees no date or past data. -/
namespace Rule30.TrackLyric.West.Probe.Sync
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track.Shape (table)
open Stretch (high exponent dyadic up rawData)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

def maxWidth : List Word → Nat
  | [] => 0
  | x::l => max x.length (maxWidth l)
def capacity (p : CTS.Program) := maxWidth (List.ofFn p.rules)
def stride (p : CTS.Program) := max 1 (capacity p)
def beginTime := Station.deadline
def level (p : CTS.Program) (N k : Nat) := N+1+stride p*k
def block (p : CTS.Program) (N k : Nat) := 8^(level p N k)
def epoch (p : CTS.Program) (N k : Nat) := period p*block p N k
def depth (p : CTS.Program) (N k : Nat) := exponent p-1+3*level p N k
def interval (p : CTS.Program) (N k : Nat) := 3*2^(depth p N k)
def date (p : CTS.Program) (w : Word) (k t : Nat) := epoch p w.length k+t

variable {p : CTS.Program} {w u v : Word} {a : Bool} {k n j t : Nat}

theorem maxBound {l : List Word} (a : u∈l) : u.length≤maxWidth l := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    rw [maxWidth]
    rcases List.mem_cons.mp a with rfl|b
    · exact Nat.le_max_left ..
    exact Nat.le_trans (ih b) (Nat.le_max_right ..)

theorem room (p : CTS.Program) (k : Nat) (b : Bool) :
    (Queue.production p (3*k) b).length≤capacity p := by
  cases b with
  | false => exact Nat.zero_le _
  | true => exact maxBound (List.mem_ofFn.mpr ⟨Queue.phase p (3*k),rfl⟩)

theorem bound (p : CTS.Program) (w : Word) (k : Nat) :
    Empty.tailAt p w k≤w.length+stride p*k := by
  induction k with
  | zero => change 0+w.length≤_;omega
  | succ k ih =>
    rw [Nat.mul_succ]
    have y : 1≤stride p := Nat.le_max_left ..
    have d : capacity p≤stride p := Nat.le_max_right ..
    cases e : line p w k with
    | nil =>
      have u : line p w (k+1)=[] := by
        change HiddenTile.Ivy.Fifo.line p w (k+1)=[]
        rw [HiddenTile.Ivy.Fifo.tick,show HiddenTile.Ivy.Fifo.line p w k=[] from e]
        rfl
      rw [Empty.tailAt,e,List.length_nil] at ih
      rw [Empty.tailAt,u,List.length_nil]
      omega
    | cons b v =>
      rw [advanceTail e]
      have := room p k b
      omega

theorem size (_i : 0<k) (p : CTS.Program) (w : Word) :
    Empty.tailAt p w k+1≤level p w.length k := by
  have h := bound p w k
  unfold level
  omega

theorem span (p : CTS.Program) (N k : Nat) :
    epoch p N k=4*2^(depth p N k) := by
  have h : 1≤exponent p := by unfold exponent;omega
  rw [epoch,block,(dyadic p).1,depth,Nat.pow_add,Nat.pow_mul,
    show (2:Nat)^3=8 by rfl,←Nat.mul_assoc 4]
  conv => lhs;rw [show exponent p=exponent p-1+1 by omega,Nat.pow_succ]
  rw [show 2*(2^(exponent p-1)*2)=4*2^(exponent p-1) by omega]

theorem jump (p : CTS.Program) (N k : Nat) :
    8*epoch p N k≤epoch p N (k+1) := by
  have d : level p N k+1≤level p N (k+1) := by
    have a : 1≤stride p := Nat.le_max_left ..
    rw [level,level,Nat.mul_succ];omega
  have y := Nat.mul_le_mul_left (period p)
    (Nat.pow_le_pow_right (by decide : 0<8) d)
  rw [Nat.pow_succ 8,←Nat.mul_assoc,Nat.mul_comm _ 8] at y
  exact y

theorem early (o : opening p w k t) (i : 0<k) :
    8*t≤epoch p w.length k := by
  have d := Nat.mul_le_mul_left (period p)
    (Nat.pow_le_pow_right (by decide : 0<8) (size i p w))
  rw [Nat.pow_succ 8,←Nat.mul_assoc,Nat.mul_comm _ 8] at d
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Roll.passed o)) d

theorem next (p : CTS.Program) (N k : Nat) :
    epoch p N (k+1)=epoch p N k*8^stride p := by
  rw [epoch,epoch,block,block,level,level,Nat.mul_succ,←Nat.add_assoc,
    Nat.pow_add 8 (N+1+stride p*k),Nat.mul_assoc]

end Rule30.TrackLyric.West.Probe.Sync
