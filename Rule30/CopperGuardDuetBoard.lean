import Rule30.CopperGuardDuetSource
import Rule30.QueueVetoWindowResult
/-!
An opportunity at a fixed rank of any cyclic tag system. The
opposite polarity costs half a period. Rank, tape width and
slack can be selected uniformly per input size. Matching is a
separate statement about the unmodified source execution.
-/
namespace Rule30.Copper.GuardDuet
open Rotor.Front.Pair.Compass
open Watched.Control.Motion.Duet (Map State)

structure Board where
  program : CTS.Program
  fs : List Map
  seed : State
  flip : Bool
  index : Nat
  width : Nat
  k : Nat
  room : 2*span fs.length+34≤index

end Rule30.Copper.GuardDuet

namespace Rule30.Copper.GuardDuet.Board
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open QueueVeto
set_option maxRecDepth 8192
variable (b : Board)

open Watched.Control.Motion.Duet (compute)
open Watched.Control.Motion.Duet renaming first → primary

def socket : GuardFork.Socket := ⟨b.program,0,0,0⟩
def rate := b.socket.period
def good := primary (compute b.fs b.seed)
def bad := !b.good
def target := b.good ^^ b.flip
def scale := 2^b.index
def size := 2^b.width
def unit := b.rate*b.scale
def half := b.rate*2^(b.index+1)
def flight := 2*b.half
def cut : Int := -2*↑b.flight
def resolve := span b.fs.length
def release := b.unit*(1+2*b.flip.toNat+4*(b.size+1+b.k))
def opening := b.release-b.resolve
def land := b.release+b.flight
def trigger := b.land+2

def current (w : Word) := state b.program w
def tape (w : Word) := (b.current w b.index).tape
def moment (w : Word) := age b.index (b.tape w)
def tick (w : Word) := b.rate*b.moment w

structure Matches (w : Word) : Prop where
  active : live b.program w (b.index+1)
  front : ∃ u,b.tape w=b.target::u
  bound : (b.tape w).length≤b.width

theorem speed : 0<b.rate := Nat.two_pow_pos _

theorem enough : 16+b.resolve≤b.unit := by
  have h : b.index<b.scale := Nat.lt_two_pow_self
  have g : b.scale≤b.unit := Nat.le_mul_of_pos_left _ b.speed
  have := b.room
  unfold resolve;omega

theorem duration : b.half=2*b.unit ∧ b.flight=4*b.unit := by
  have e : b.half=2*b.unit := by
    rw [half,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 2];rfl
  rw [flight,e];omega

theorem gap : 0<b.flight ∧ b.cut≤ -2 := by
  have := b.enough
  have := b.duration
  unfold cut;omega

theorem opened : b.opening+b.resolve=b.release := by
  have g : b.unit≤b.release := Nat.le_mul_of_pos_right _ (by omega)
  have := b.enough
  unfold opening;omega

variable {b} {w : Word}

theorem Matches.follow (h : b.Matches w) : b.tick w<b.opening := by
  have g := (Queue.Binary.bounds (b.tape w)).2
  rw [Nat.pow_succ] at g
  have l : 2^(b.tape w).length≤b.size :=
    Nat.pow_le_pow_right (by decide) h.bound
  have z := Nat.mul_le_mul_left b.unit
    (show 2*body (b.tape w)+5+4≤1+2*b.flip.toNat+4*(b.size+1+b.k) by omega)
  rw [Nat.mul_add b.unit (2*body _+5)] at z
  have := b.enough
  rw [opening,release,tick,moment,age,←Nat.mul_assoc]
  change b.unit*(2*body (b.tape w)+5)<_
  omega

theorem Matches.residue (h : b.Matches w) :
    ∃ m, b.release=b.tick w+b.half*(2*m+b.bad.toNat) := by
  obtain ⟨u,e⟩ := h.front
  have g := (Queue.Binary.bounds u).2
  have l : 2^(u.length+1)≤b.size :=
    Nat.pow_le_pow_right (by decide) (by have := h.bound;rw [e,List.length_cons] at this;exact this)
  refine ⟨b.size-1+b.k-body u+(b.flip && b.good).toNat,?_⟩
  rw [release,tick,moment,age,←Nat.mul_assoc,b.duration.1,Nat.mul_comm 2 b.unit,
    Nat.mul_assoc b.unit,e,body]
  change b.unit*_=b.unit*_+b.unit*_
  rw [←Nat.mul_add]
  congr 1
  unfold bad target
  cases b.good <;> cases b.flip <;> simp <;> omega

end Rule30.Copper.GuardDuet.Board
