import Rule30.QueueDialDuplexCore

/-! Every 2^m-th bit carries the fixed 17-slot block. The intermediate letters may be arbitrary. The even sweeps consume exactly 40n−680 commands. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Duplex
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000


def Good (m : Nat) (a b : Bool) (w : Word) :=
  w.length=2^m*17 ∧ ∀ i : Fin 17,w[2^m*i.val]?=(block a b)[i.val]?
def first (w : Word) := (w[(w.length/17)*10]?).getD false
def second (w : Word) := (w[(w.length/17)*14]?).getD false
def base (w : Word) := 40*w.length-680
def rank (w : Word) := 40*w.length+566
def source (m : Nat) (a b : Bool) : Word :=
  List.ofFn fun i : Fin (2^m*17) =>
    if i.val%2^m=0 then ((block a b)[i.val/2^m]?).getD false else false

variable {m : Nat} {a b : Bool} {w : Word}

theorem concrete (m : Nat) (a b : Bool) : Good m a b (source m a b) := by
  refine ⟨List.length_ofFn,?_⟩
  intro i
  have g := Nat.two_pow_pos m
  have l : 2^m*i.val<(source m a b).length := by
    rw [source,List.length_ofFn]
    exact Nat.mul_lt_mul_of_pos_left i.isLt g
  rw [List.getElem?_eq_getElem l]
  have h : i.val<(block a b).length := i.isLt
  simp [source,Nat.mul_div_cancel_left _ g,List.getElem?_eq_getElem h]

theorem length (v : Good m a b w) : 17≤w.length := by
  have := Nat.two_pow_pos m
  rw [v.1];omega

theorem inputs (v : Good m a b w) : first w=a ∧ second w=b := by
  rw [first,second,v.1,Nat.mul_div_cancel _ (by decide : 0<17),
      show (10:Nat)=(⟨10,by decide⟩:Fin 17).val from rfl,
      show (14:Nat)=(⟨14,by decide⟩:Fin 17).val from rfl,v.2,v.2]
  exact ⟨rfl,rfl⟩

theorem same (g : Good 0 a b w) : w=block a b := by
  apply List.ext_getElem?
  intro i
  by_cases e : i<17
  · simpa using g.2 ⟨i,e⟩
  rw [List.getElem?_eq_none (by have l := g.1;change w.length=17 at l;omega),
    List.getElem?_eq_none (by change 17≤_;omega)]

theorem half (g : Good (m+1) a b w) : Good m a b (thin w) := by
  constructor
  · rw [Track.thin_length,g.1,Nat.pow_succ];omega
  intro i
  rw [Track.thin_at,←Nat.mul_assoc,←Nat.pow_succ',g.2]

theorem lower (g : Good m a b w) (t : Nat) :
    atRank P w (base w+t)=atRank P (block a b) t := by
  induction m generalizing w with
  | zero =>
    rw [same g,show base (block a b)=0 from rfl,Nat.zero_add]
  | succ m ih =>
    have z := g.1
    rw [Nat.pow_succ] at z
    have v := Nat.two_pow_pos m
    have c : Weave.cost (machine P).compile (false,w)=20*w.length := by
      rw [Track.Timing.sweep_cost _ _ _ positive,if_neg (by decide),Nat.add_zero]
    have d : base w=Weave.cost (machine P).compile (false,w)+base (thin w) := by
      rw [c,base,base,Track.thin_length];omega
    change iterateSource CTS.next (Weave.start (machine P).compile (false,w)) (base w+t)=_
    rw [d,Nat.add_assoc,Code.plus,Weave.step,Weave.Machine.exactly,
      Track.halve,decide_eq_false (by omega : w.length%2≠1)]
    exact ih (half g)

theorem below (g : Good m a b w) : base w+1246=rank w := by
  have := length g
  unfold base rank;omega

theorem compressed (g : Good m a b w) :
    (machine P).state (false,w) m=(false,block a b) := by
  obtain ⟨u,z,d,f⟩ := Track.down P w m 17 g.1
  rw [z]
  suffices u=block a b by rw [this]
  apply List.ext_getElem?
  intro i
  by_cases e : i<17
  · rw [f];exact g.2 ⟨i,e⟩
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by change 17≤_;omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Duplex
