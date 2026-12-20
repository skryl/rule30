import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairArmRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The joint arrival consists of a four-state marker and either zero or one leading pulse. High is encoded by zero pulses. A common head distinguishes the eight arrivals, retaining all four modes on low and merging them on high.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Offset
open Link

variable {x s : Tape} {n : Nat} {b : Bool} {i : Fin 4}

abbrev Mode := Fin 4
abbrev Phase := BoundaryPin.Phase

def encode : Mode → Bits
  | 0 => (true,true)
  | 1 => (false,false)
  | 2 => (true,false)
  | _ => (false,true)

def mode : Bits → Mode
  | (true,true) => 0
  | (false,false) => 1
  | (true,false) => 2
  | (false,true) => 3

def State (x : Tape) (n : Nat) (b : Bool) (i : Mode) :=
  Meter.State x n (!b).toNat (encode i)

def front (b : Bool) (i : Mode) := (stack (!b).toNat).reverse++label (encode i)

theorem arrive (h : State x n b i) : Future x n (front b i) := by
  apply h.initial.future.join
  rw [List.length_reverse,stack,train_size]
  exact h.launch.future

def word : Nat := 0x3ecbe327a9a455628
def lead := (digits "200121201220002021212120021221201220121220122212002121").reverse

def first : Bool → Mode → Trace
  | true,0 => digits "12121212121222121200"
  | true,1 => digits "1212121212121212121212"
  | true,2 => digits "12121212121212212121212"
  | true,_ => digits "1212121212121202000021222"
  | false,0 => digits "1212121212121202001212002020200"
  | false,1 => digits "1212121212121202001212122012202020"
  | false,2 => digits "121212121212120200121212202120200"
  | false,_ => digits "1212121212121202001212122002122001220"

def second : Bool → Mode → Trace
  | true,0 => digits "22021222021212202020202020202020202"
  | true,1 => digits "22021222021212202020202020202020202"
  | true,2 => digits "22021222021212202020202020202020202"
  | true,_ => digits "2202122202121220202020202020202020212"
  | false,0 => digits "220212220212122020202020202020201220002122"
  | false,1 => digits "22021222021212202020202020202020000121200212212"
  | false,2 => digits "2202122202121220202020202020202000020202002020"
  | false,_ => digits "220212220212122020202020202020200000212221212222"

def third : Bool → Mode → Trace
  | true,0 => digits "01220122012200012202121221212002120202020202020202"
  | true,1 => digits "01220122012200012202121221212002120202020202020202"
  | true,2 => digits "01220122012200012202121221212002120202020202020202"
  | true,_ => digits "01220122012200012202121221212002120202020202020202"
  | false,0 => digits "0122012201220001220212122121200212020202020212212120202"
  | false,1 => digits "012201220122000122021212212120021202020202020200212202121212"
  | false,2 => digits "0122012201220001220212122121200212020202020212222221212"
  | false,_ => digits "01220122012200012202121221212002120202020202021201220212122"

def mark : Bool → Mode → Trace
  | true,0 => digits "21212121"
  | true,1 => digits "21212121"
  | true,2 => digits "21212121"
  | true,_ => digits "21212121"
  | false,0 => digits "212220200"
  | false,1 => digits "21202"
  | false,2 => digits "21220001"
  | false,_ => digits "21212121"

theorem check (b : Bool) : ∀i : Mode,
    examine 14 (word%2^16) [] (front b i) (first b i)=true ∧
    examine 14 (word/2^16%2^16) [] (first b i) (second b i)=true ∧
    examine 15 (word/2^32%2^17) [] (second b i) (third b i)=true ∧
    examine 15 (word/2^49%2^17) [] (third b i) (lead.reverse++mark b i)=true ∧
    4≤(front b i).length ∧ 4≤(first b i).length ∧ 4≤(second b i).length ∧
    4≤(third b i).length := by
  cases b <;> decide +kernel

private theorem segment {k l : Nat} {u v : Trace} (h : Window x n 66 word.testBit)
    (hn : 2≤n) (e : k+(l+2)≤66) (f : Future x (n+k) u) (r : 4≤u.length)
    (p : examine l (word/2^k%2^(l+2)) [] u v=true) : Future x (n+k+(l+2)) v := by
  have t : Window x (n+k) (l+2) (Nat.testBit (word/2^k%2^(l+2))) := by
    intro j hj
    rw [Nat.add_assoc,h _ (by omega),Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,
      Nat.testBit_div_two_pow,Nat.add_comm k j]
  rw [past_irrelevant r _ _ _ (trace x (n+k) 4)] at p
  exact examine_ok (n:=n+k) (l:=l) (by omega) t rfl f p

def head (s : Tape) := Rec.concat word.testBit 66 (Repeat.unscan lead s)

theorem classify (hn : 2≤n) (h : State x n b i) (d : drop x n=head s) :
    Mark (steps x 54) (n+66) (mark b i) ∧ drop (steps x 54) (n+66)=s := by
  obtain ⟨w,g⟩ := Stage.unpack d
  obtain ⟨z,r,t,v,p,q,u,k⟩ := check b i
  have p₁ := segment (k:=0) (l:=14) (v:=first b i) w hn (by decide) (arrive h) p
    (by rw [Nat.pow_zero,Nat.div_one];exact z)
  have p₂ := segment (k:=16) (l:=14) w hn (by decide) p₁ q r
  have p₃ := segment (k:=32) (l:=15) w hn (by decide) p₂ u t
  obtain ⟨e,m⟩ := Live.split (segment (k:=49) (l:=15) w hn (by decide) p₃ k v)
  exact ⟨⟨m⟩,by rw [Repeat.before,show trace (steps x 54) (n+66) 54=lead from e,
    g,Repeat.packed]⟩

end Offset

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
