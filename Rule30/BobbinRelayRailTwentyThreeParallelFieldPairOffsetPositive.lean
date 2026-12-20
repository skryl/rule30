import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairOffsetCommand

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A second fixed receiver uses one pulse for high and zero pulses for low. A single physical bit at tick 15 contains the command. On low all four modes are kept distinct. On high all enter the reset mode.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Offset
open Link

variable {x s : Tape} {n : Nat} {b : Bool} {i : Fin 4}

namespace Positive

def encode : Mode → Bits
  | 0 => (false,true)
  | 1 => (true,true)
  | 2 => (false,false)
  | _ => (true,false)

def State (x : Tape) (n : Nat) (b : Bool) (i : Mode) :=
  Meter.State x n b.toNat (encode i)

def front (b : Bool) (i : Mode) := (stack b.toNat).reverse++label (encode i)

theorem arrive (h : State x n b i) : Future x n (front b i) := by
  apply h.initial.future.join
  rw [List.length_reverse,stack,train_size]
  exact h.launch.future

def word : Nat := 0x16357ecc
def lead := (digits "01220122012202121202001").reverse

def first : Bool → Mode → Trace
  | false,0 => digits "122220122202122002120202"
  | false,1 => digits "122220122202122020122"
  | false,2 => digits "122220122202122120001220"
  | false,_ => digits "1222201222021212220"
  | true,0 => digits "12222012220212201212121220121212020"
  | true,1 => digits "1222201222021220121212121212000"
  | true,2 => digits "12222012220212201212121220121221212"
  | true,_ => digits "1222201222021220121212122020212"

def mark : Bool → Mode → Trace
  | false,0 => digits "212201"
  | false,1 => digits "21212121"
  | false,2 => digits "21201"
  | false,_ => digits "21222021"
  | true,0 => digits "21222021"
  | true,1 => digits "21222021"
  | true,2 => digits "21222021"
  | true,_ => digits "21222021"

theorem check (b : Bool) : ∀i : Mode,
    examine 14 (word%2^16) [] (front b i) (first b i)=true ∧
    examine 14 (word/2^16%2^16) [] (first b i) (lead.reverse++mark b i)=true ∧
    4≤(front b i).length ∧ 4≤(first b i).length := by
  cases b <;> decide +kernel

def head (s : Tape) := Rec.concat word.testBit 32 (Repeat.unscan lead s)

theorem classify (hn : 2≤n) (h : State x n b i) (d : drop x n=head s) :
    Mark (steps x 23) (n+32) (mark b i) ∧ drop (steps x 23) (n+32)=s := by
  obtain ⟨w,g⟩ := Stage.unpack d
  obtain ⟨q,r,t,v⟩ := check b i
  have w₁ : Window x n 16 (Nat.testBit (word%2^16)) := by
    intro j l
    rw [w _ (by omega),Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  have w₂ : Window x (n+16) 16 (Nat.testBit (word/2^16%2^16)) := by
    intro j l
    rw [Nat.add_assoc,w _ (by omega),Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,
      Nat.testBit_div_two_pow,Nat.add_comm 16 j]
  rw [past_irrelevant t _ _ _ (trace x n 4)] at q
  rw [past_irrelevant v _ _ _ (trace x (n+16) 4)] at r
  have p := examine_ok (l:=14) hn w₁ rfl (arrive h) q
  obtain ⟨e,m⟩ := Live.split (examine_ok (l:=14) (by omega) w₂ rfl p r)
  exact ⟨⟨m⟩,by rw [Repeat.before,show trace (steps x 23) (n+32) 23=lead from e,
    g,Repeat.packed]⟩

end Positive

end Offset

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
