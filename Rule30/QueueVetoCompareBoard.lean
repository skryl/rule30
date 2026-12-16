import Rule30.QueueVetoCompare
import Rule30.QueueVetoBobbinResult

/-! Settings for a reusable Bobbin equality receiver. The rank and
tape length bound describe the desired opportunity. Matching below
is a certificate for a source path, outside the physical installer. -/
namespace Rule30.QueueVeto.Compare
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Bobbin (rate socket program speed rpm)
open CyclicScan
set_option maxRecDepth 8192

structure Board where
  ps : Pairs
  index : Nat
  width : Nat
  k : Nat
  room : 62*ps.length+17≤index

namespace Board
variable (b : Board)

def n := b.ps.length
def good := same b.ps
def bad := !b.good
def scale := 2^b.index
def size := 2^b.width
def unit := rate*b.scale
def half := rate*2^(b.index+1)
def flight := 2*b.half
def cut : Int := -2*↑b.flight
def resolve := 33*b.n+10
def release := b.unit*(1+4*(b.size+1+b.k))
def opening := b.release-b.resolve
def land := b.release+b.flight
def trigger := b.land+2

def current (w : Word) := state program w
def tape (w : Word) := (current w b.index).tape
def moment (w : Word) := age b.index (b.tape w)
def tick (w : Word) := rate*b.moment w

structure Matches (w : Word) : Prop where
  active : live program w (b.index+1)
  front : ∃ u,b.tape w=b.good::u
  bound : (b.tape w).length≤b.width

theorem enough : 16+b.resolve≤b.unit := by
  have h : b.index<b.scale := Nat.lt_two_pow_self
  have g : 2*b.scale≤b.unit := Nat.mul_le_mul_right _
    (show 2≤rate by rw [Bobbin.rateEq];decide)
  have := b.room
  unfold resolve n;omega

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
namespace Matches

theorem follow (h : b.Matches w) : b.tick w<b.opening := by
  have g := (Queue.Binary.bounds (b.tape w)).2
  rw [Nat.pow_succ] at g
  have l : 2^(b.tape w).length≤b.size :=
    Nat.pow_le_pow_right (by decide) h.bound
  have z := Nat.mul_le_mul_left b.unit
    (show 2*body (b.tape w)+5+4≤1+4*(b.size+1+b.k) by omega)
  rw [Nat.mul_add b.unit (2*body _+5)] at z
  have := b.enough
  rw [opening,release,tick,moment,age,←Nat.mul_assoc]
  change b.unit*(2*body (b.tape w)+5)<_
  omega

theorem residue (h : b.Matches w) :
    ∃ m, b.release=b.tick w+b.half*(2*m+b.bad.toNat) := by
  obtain ⟨u,e⟩ := h.front
  have g := (Queue.Binary.bounds u).2
  have l : 2^(u.length+1)≤b.size :=
    Nat.pow_le_pow_right (by decide) (by have := h.bound;rw [e,List.length_cons] at this;exact this)
  refine ⟨b.size-1+b.k-body u,?_⟩
  rw [release,tick,moment,age,←Nat.mul_assoc,b.duration.1,Nat.mul_comm 2 b.unit,
    Nat.mul_assoc b.unit,e,body]
  change b.unit*_=b.unit*_+b.unit*_
  rw [←Nat.mul_add]
  congr 1
  unfold bad
  cases b.good <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_true,
    Bool.toNat_false] <;> omega

end Matches
end Board
end Rule30.QueueVeto.Compare
