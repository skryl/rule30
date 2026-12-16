import Rule30.QueueDialDepthResult
import Rule30.QueueVetoStrideDensity
import Rule30.CompassQueueBinaryDrift

/-! Advance a finite set of possible eastern words while increasing the retained width by at most one. A two-bit overhang covers every possible extension. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tide
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base same)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move elapsed)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
set_option maxRecDepth 4096

open ForwardLoom.Bobbin (X Y source)
open ForwardLoom.Bobbin.Fifo (letters children)
open ForwardLoom.Bobbin.Fifo.Depth (tree)
open Copper.Loom (joined)
open Seal (Layout)
open Flare.Mill.Socket (deadline)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "loadXY" => ForwardLoom.Bobbin.Fifo.load
set_option maxHeartbeats 500000

open Flare (back pass)
open Center.Reverse (word)
set_option maxRecDepth 6000


structure Shape where
  width : Nat
  values : List Nat

def Holds (x : Row) (a p : Int) (s : Shape) :=
  Base x a p ∧ Center.Reverse.word x a s.width∈s.values

def Safe (p : Int) (d : Bool) (s r : Shape) :=
  decide (0<s.width ∧ s.width≤r.width ∧ r.width≤s.width+1) &&
  s.values.all fun w => (List.range 4).all fun u =>
    let v := w+2^s.width*u
    decide (d=true ∨ Flare.bit (p-1)=true ∨ v.testBit 0=Flare.bit p) &&
    decide (Flare.pass r.width p d v∈r.values)

variable {x : Row} {a p : Int} {d : Bool} {s r : Shape}

theorem next (h : Holds x a p s) (e : Safe p d s r=true) :
    Holds (Rule30.step x) (a-Flare.back d) (p+39-Flare.back d) r := by
  rw [Safe,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at e
  obtain ⟨⟨b,f,z⟩,c₀⟩ := e
  let v := Center.Reverse.word x a (r.width+1)
  have j : v%2^s.width=Center.Reverse.word x a s.width := Flare.Port.shrink _ _ _ _ (by omega)
  have t : v<2^s.width*4 := Nat.lt_of_lt_of_le (Center.Reverse.short ..)
    (by rw [show 2^s.width*4=2^(s.width+2) by rw [Nat.pow_add]]
        exact Nat.pow_le_pow_right (by decide) (by omega))
  have l : v/2^s.width<4 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    (by rwa [Nat.mul_comm])
  have u := List.all_eq_true.mp (c₀ _ h.2) _ (List.mem_range.mpr l)
  rw [←j,Nat.mod_add_div,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at u
  constructor
  · apply h.1.next
    rw [show v.testBit 0=x a by unfold v;rw [Center.word_bit _ _ (by omega),Int.natCast_zero,Int.add_zero]] at u
    exact u.1
  have c : x (a-1)=Flare.bit (p-1) := by rw [h.1 _ (by omega),show p+(a-1-a)=p-1 by omega]
  have g : x (a-2)=Flare.bit (p-2) := by rw [h.1 _ (by omega),show p+(a-2-a)=p-2 by omega]
  have q := u.2
  cases d
  · have w := Center.Masks.word_next x (a-1) r.width
    rw [Int.sub_add_cancel,c] at w
    rw [Flare.back,if_neg (by decide),Int.sub_zero,w]
    exact q
  have w := Center.Masks.word_next x (a-2) r.width
  rw [show a-2+1=a-1 by omega,
    show Center.Reverse.word x (a-1) (r.width+1)=(x (a-1)).toNat+2*Center.Reverse.word x (a-1+1) r.width from rfl,
    g,c,Int.sub_add_cancel] at w
  rw [Flare.back,if_pos rfl,w]
  rw [Flare.pass,if_pos rfl,show v=Center.Reverse.word x a (r.width+1) from rfl,Center.Reverse.crop] at q
  exact q

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tide
