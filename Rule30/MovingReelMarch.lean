import Rule30.MovingReelPulse
import Rule30.PacketSpatial

/-!
A 26-tick copy of a generated bit to a station 13 sites west.
The active strip starts at site −13. Site −14 supplies one
fixed trace. Every bit entering from the east is unrestricted.
-/
namespace Rule30.MovingReel.March
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback (extend)
open Center (driven)
open Center.Reverse (word short crop)

def west := 0x3563e54
def east := 0x800023
def head := 0x87
def size (b : Bool) := if b then 4 else 7
def input (b : Bool) := if b then 10 else 82
def output (b : Bool) := if b then 74 else 82
def width (b : Bool) := 13+size b
def start (b : Bool) := head+2^13*input b

def stepPair (b : Bool) (t w : Nat) :=
  [driven w (west.testBit t)%2^width b,
   driven (w+2^width b) (west.testBit t)%2^width b]

def trace (b : Bool) : Nat → List Nat
  | 0 => [start b]
  | t+1 => ((trace b t).flatMap (stepPair b t)).eraseDups

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem pass (b : Bool) (i : Fin 26) :
    ∀w∈trace b i.val,west.testBit i.val=true ∨ w.testBit 0=east.testBit i.val := by
  cases b <;> decide +revert +kernel

private theorem deliver (b : Bool) :
    ∀w∈trace b 26,w%128=output b := by
  cases b <;> decide +kernel

theorem dedup (w : Nat) (s v : List Nat) (h : w∈s ∨ w∈v) :
    w∈List.eraseDups.loop s v := by
  induction s generalizing v with
  | nil => simpa [List.eraseDups.loop] using h
  | cons x s ih =>
    rw [List.eraseDups.loop]
    rw [List.mem_cons] at h
    split
    · rename_i m
      apply ih
      rcases h with (rfl|g)|g
      · exact .inr (List.mem_of_elem_eq_true m)
      · exact .inl g
      exact .inr g
    apply ih
    rcases h with (rfl|g)|g
    · exact .inr List.mem_cons_self
    · exact .inl g
    exact .inr (List.mem_cons_of_mem _ g)

variable {z : Row} {b : Bool} {t : Nat}

def Token (z : Row) (b : Bool) := word z 0 (size b)=input b
def Strip (z : Row) (b : Bool) (t : Nat) := word z (-13) (width b)∈trace b t

theorem joined (z : Row) (i : Int) (k n : Nat) :
    word z i (k+n)=word z i k+2^k*word z (i+k) n := by
  induction k generalizing i with
  | zero => simp [word]
  | succ k ih =>
    rw [Nat.succ_add,word,word,ih,Nat.mul_add,Nat.pow_succ,←Nat.add_assoc,
      Nat.mul_comm (2^k) 2,Nat.mul_assoc,show i+↑(k+1:Nat)=i+1+↑k by omega]

theorem cropped (z : Row) (i : Int) (k n : Nat) (l : k≤n) :
    word z i n%2^k=word z i k := by
  rw [←Nat.add_sub_of_le l,joined,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (short ..)]

theorem begin (g : word z (-13) 13=head) (e : Token z b) : Strip z b 0 := by
  rw [Strip,trace,List.mem_singleton,width,joined,g,show (-13:Int)+↑(13:Nat)=0 by decide]
  unfold Token at e
  rw [e];rfl

theorem Strip.boundary (a : Strip z b t) (l : t<26) :
    west.testBit t=true ∨ z (-13)=east.testBit t := by
  have h := pass b ⟨t,l⟩ _ a
  dsimp only at h
  rw [Center.word_bit _ _ (by unfold width;omega),Int.natCast_zero,Int.add_zero] at h
  exact h

theorem Strip.next (a : Strip z b t) (e : z (-14)=west.testBit t) : Strip (step z) b (t+1) := by
  rw [Strip,trace,show (-13:Int)= -14+1 by decide,Center.Masks.word_next,e]
  apply dedup _ _ [] (.inl _)
  apply List.mem_flatMap.mpr
  refine ⟨_,a,?_⟩
  rw [show (-14:Int)+1= -13 by decide]
  rcases extend z (-13) (width b) with h|h <;> simp [h,stepPair]

theorem Strip.finish (a : Strip z b 26) : word z (-13) 7=output b := by
  have h := deliver b _ a
  rw [show 128=2^7 by decide,cropped _ _ _ _ (by unfold width;omega)] at h
  exact h

end Rule30.MovingReel.March
