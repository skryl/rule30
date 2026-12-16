import Rule30.TrackSignalAnchor
/-!
The B67 table. At a thinning pass a letter emits 12 raw
bits. A substitution pass emits either 12 or 4+8|P| bits.
This section accounts for raw commands, not physical ticks.
-/
namespace Rule30.Copper.GuardTrack
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
set_option maxRecDepth 8192

def table (P : Word) := (machine P).compile
def source (P : Word) := Weave.program (table P)
def packet (P : Word) (p a : Bool) := middle ((table P).write p a)
def size (h : Nat) := 2^h*5
def sample (w : Word) (i : Nat) := (w[2^i]?).getD false
def chosen (w : Word) (h : Nat) := sample w (h+1)
def atCommand (P w : Word) := Queue.Flare.Focus.Path.state (source P) (input w)

variable (P w : Word)

theorem routes (a : Bool) :
    packet P false a=Weave.record (some a)++Weave.record none ∧
    packet P true a=middle ((Track.emit P a).map some)++Weave.record none := by
  constructor
  · cases a <;> rfl
  simp [packet,table,Machine.compile,Machine.route,machine,middle]

theorem printLength :
    (middle (w.map some)).length=8*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,middle,List.flatMap_cons,List.length_append,←middle,ih,
      show (Weave.record (some a)).length=8 by cases a <;> rfl,List.length_cons]
    omega

theorem packetLength (a : Bool) :
    (packet P false a).length=12 ∧
    (packet P true a).length=8*(Track.emit P a).length+4 := by
  rw [(routes P a).1,(routes P a).2,List.length_append,List.length_append,printLength]
  cases a <;> exact ⟨rfl,rfl⟩

theorem packetBound (p a : Bool) :
    (packet P p a).length≤12+8*P.length := by
  cases p
  · rw [(packetLength P a).1];omega
  rw [(packetLength P a).2]
  cases a <;> simp [Track.emit] <;> omega

theorem generation (p a : Bool) :
    cost (table P) (p,a::w)=8+(packet P p a).length+cost (table P) (p,w) := by
  simp only [cost,stream,List.length_cons,List.flatMap_cons,middle,List.flatMap_append,
    List.length_append,packet]
  omega

theorem thinning :
    cost (table P) (false,w)=20*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [generation,(packetLength P a).1,ih,List.length_cons];omega

theorem substitution :
    cost (table P) (true,w)≤(20+8*P.length)*w.length := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons a w ih =>
    rw [generation,List.length_cons,Nat.mul_succ]
    have := packetBound P true a
    omega

theorem initial : CTS.initial (source P) (input w)=start (table P) (false,w) := rfl

theorem get {h : Nat} (l : w.length=size h) :
    w[2^h*2]?=some (chosen w h) := by
  have z : 2^h*2<w.length := by have := Nat.two_pow_pos h;unfold size at l;omega
  rw [chosen,sample,Nat.pow_succ,List.getElem?_eq_getElem z];rfl

end Rule30.Copper.GuardTrack
