import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairMeterEmit

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A fixed forty-four-ray head classifies all four bounded delays. Its first 42 chronological trits are independent of the input and of the prepared suffix.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Dfa
open Link

variable {x s : Tape} {n : Nat} {i : Fin 4} {p : Bits}

def head : Nat := 0x1319e90e0b8
def lead := (digits "012221212200002020122121221212002122120021").reverse
def front (i : Fin 4) := (stack i.val).reverse++register false

def t1 : Fin 4 → Trace
  | 0 => digits "222121222202121222021212"
  | 1 => digits "222121222202121221202020202001220"
  | 2 => digits "22212122220212122120202021212120200122012120"
  | _ => digits "2221212222021212212020202121212020002020122212122000212212"

def t2 : Fin 4 → Trace
  | 0 => digits "20020212012122121212121220202120121212"
  | 1 => digits "20020212012122121212121220202121222202122120"
  | 2 => digits "200202120121221212121212202021212220122000012120201220"
  | _ => digits "2002021201212212121212122020212122201220000202012212122021202000002"

def mark : Fin 4 → Trace
  | 0 => digits "2220"
  | 1 => digits "22001220002"
  | 2 => digits "220122020122"
  | _ => digits "22012202001212201"

theorem test : ∀i : Fin 4,
    examine 12 (head%2^14) [] (front i) (t1 i)=true ∧ 4≤(front i).length ∧
    examine 13 (head/2^14%2^15) [] (t1 i) (t2 i)=true ∧ 4≤(t1 i).length ∧
    examine 13 (head/2^29%2^15) [] (t2 i) (lead.reverse++mark i)=true ∧
    4≤(t2 i).length := by decide +kernel

private theorem segment {k l : Nat} {u v : Trace} (h : Window x n 44 head.testBit)
    (hn : 2≤n) (e : k+(l+2)≤44) (f : Future x (n+k) u) (r : 4≤u.length)
    (p : examine l (head/2^k%2^(l+2)) [] u v=true) : Future x (n+k+(l+2)) v := by
  have t : Window x (n+k) (l+2) (Nat.testBit (head/2^k%2^(l+2))) := by
    intro j hj
    rw [Nat.add_assoc,h _ (by omega),Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,
      Nat.testBit_div_two_pow,Nat.add_comm k j]
  rw [past_irrelevant r _ _ _ (trace x (n+k) 4)] at p
  exact examine_ok (n:=n+k) (l:=l) (by omega) t rfl f p

def header (s : Tape) := Rec.concat head.testBit 44 (Repeat.unscan lead s)

theorem classify (hn : 2≤n) (h : Meter.State x n i.val (false,false)) (d : drop x n=header s) :
    Mark (steps x 42) (n+44) (mark i) ∧ drop (steps x 42) (n+44)=s := by
  have p : Future x n (front i) := by
    apply h.initial.future.join
    rw [List.length_reverse,stack,train_size]
    exact h.launch.future
  obtain ⟨w,z⟩ := Stage.unpack d
  obtain ⟨a,b,c,e,f,g⟩ := test i
  have v := segment (k:=0) (l:=12) (v:=t1 i) w hn (by decide) p b
    (by rw [Nat.pow_zero,Nat.div_one];exact a)
  have r := segment (k:=14) (l:=13) w hn (by decide) v e c
  have y := segment (k:=29) (l:=13) w hn (by decide) r g f
  obtain ⟨m,t⟩ := Live.split y
  exact ⟨⟨t⟩,by rw [Repeat.before,show trace (steps x 42) (n+44) 42=lead from m,z,Repeat.packed]⟩

end Dfa

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
