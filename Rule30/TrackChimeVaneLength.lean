import Rule30.TrackChimeVaneContact
import Rule30.DoubleRelayBobbinTrackLatchEdgeEmitter

namespace Rule30.TrackChime.Vane
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready code span)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxHeartbeats 2500000
open Rule30.Plan.Packed (join)

/-! A fixed nonerasing eight-rule table, with a family of arbitrarily
long inputs. Every two sweeps take the surviving digit at position two
back to position two in a progressively shorter word. -/

open Rule30.DoubleRelay.Bobbin.Track
open Rule30.DoubleRelay.Bobbin.Track.Latch (Emitter)
open Rule30.DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)

def P : Word := [false,true,false,false,true]

def length : Nat → Nat
  | 0 => 19
  | h+1 => 4*length h-23

def stem (n : Nat) (a b c : Bool) : Word :=
  a :: false :: b :: false :: false :: c :: Z (n-6)
def input (h : Nat) (b : Bool) := stem (length (h+1)) true b false
def core (h : Nat) := stem (length h) false true true

variable {n h : Nat}

theorem large (h : Nat) : 19+h≤length h := by
  induction h with
  | zero => decide
  | succ h ih => rw [length];omega

theorem size (l : 6≤n) (a b c : Bool) : (stem n a b c).length=n := by
  simp only [stem,List.length_cons,Z_length];omega

theorem sparse (a b c : Bool) (h : Nat) :
    pick 4 2 (stem (length (h+1)) a b c)=b :: Z (length h-7) := by
  have q := large h
  apply List.ext_getElem?
  intro i
  rw [pick_at_of_pos (by decide)]
  cases i with
  | zero => rfl
  | succ i =>
    rw [stem,Nat.mul_succ,show 4*i+4+2=4*i+1+1+1+1+1+1 by omega]
    simp only [List.getElem?_cons_succ,Z,List.getElem?_replicate,length]
    split <;> split <;> first | rfl | omega

theorem contract (a b c : Bool) (h : Nat) :
    (Latch.machine P).state (false,stem (length (h+1)) a b c) 2 =
      (false,if b then core h else Z (length h-5)) := by
  have q := large h
  have r : (stem (length (h+1)) a b c).length%2^(0+2)=2^0 := by
    rw [size (by rw [length];omega),length]
    change _%4=1
    omega
  rw [Latch.selected P _ 0 r,Select]
  change (false,[false] ++ (pick 4 2 _).flatMap _) = _
  rw [sparse,List.flatMap_cons,Z,emit_zeros]
  cases b
  · rw [if_neg (by decide)]
    rw [show length h-5=length h-7+1+1 by omega,Z,List.replicate_succ,List.replicate_succ]
    rfl
  rw [if_pos rfl,core,stem,show length h-6=length h-7+1 by omega,Z,List.replicate_succ]
  rfl

theorem long (m : Nat) :
    14013≤length (m*3+7) ∧ length (m*3+7)%12=5 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show (m+1)*3+7=m*3+7+1+1+1 by omega,length,length,length]
    omega

end Rule30.TrackChime.Vane
