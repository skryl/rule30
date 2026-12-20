import Rule30.BobbinLogicTailBoundaryPinBit

/-! A one-cell input with a physical output pulse. Four possible modes
arrive, one of them carrying a preparatory pulse. The two settings
of the first site choose one of two 40-ray headers. The common output
prefix lasts 32 ticks, after which the eight marker traces diverge. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 2048

namespace Field.Pair.BoundaryPulse
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n : Nat} {i : Fin 4} {b : Bool}

def skew : Fin 4 → Bits
  | 0 => (true,false)
  | 1 => (true,true)
  | 2 => (false,false)
  | _ => (false,true)

def armed (i : Fin 4) := (decide (i=0)).toNat
def source (i : Fin 4) := (stack (armed i)).reverse ++ label (skew i)
def head (b : Bool) : Nat := 0x63c27ee6f8+(!b).toNat
def lead := (digits "12121212121212000122001212020201").reverse

def splitA : Bool → Fin 4 → Trace
  | false, 0 => digits "22021212121200202122120121221212"
  | false, 1 => digits "220212121212122120122"
  | false, 2 => digits "22021212121200212212002"
  | false, _ => digits "220212121212002021201212"
  | true, 0 => digits "22021212121220202121220122012"
  | true, 1 => digits "22021212121221200212"
  | true, 2 => digits "220212121212212002122"
  | true, _ => digits "22021212121220202002020"

def splitB : Bool → Fin 4 → Trace
  | false, 0 => digits "0200212201220212122120202012202121222021212"
  | false, 1 => digits "02002122012202121221202020012"
  | false, 2 => digits "02002122012202121221202021220202"
  | false, _ => digits "020021220122021212212020202121212"
  | true, 0 => digits "02002122012202121221202012202021200212"
  | true, 1 => digits "0200212201220212122120200212212"
  | true, 2 => digits "0200212201220212122120200212212"
  | true, _ => digits "0200212201220212122120201222012"

def mark : Bool → Fin 4 → Trace
  | false, 0 => digits "220122012200020"
  | false, 1 => digits "22002"
  | false, 2 => digits "22202"
  | false, _ => digits "22021"
  | true, 0 => digits "22212002"
  | true, 1 => digits "22021"
  | true, 2 => digits "22021"
  | true, _ => digits "2212"

theorem test : ∀b : Bool,∀i : Fin 4,
    examine 12 (head b%2^14) [] (source i) (splitA b i)=true ∧ 4≤(source i).length ∧
    examine 12 (head b/2^14%2^14) [] (splitA b i) (splitB b i)=true ∧ 4≤(splitA b i).length ∧
    examine 10 (head b/2^28%2^12) [] (splitB b i) (lead.reverse++mark b i)=true ∧
    4≤(splitB b i).length := by decide +kernel

private theorem segment {k l : Nat} {u v : Trace} (h : Window x n 40 (head b).testBit)
    (hn : 2≤n) (e : k+(l+2)≤40) (f : Future x (n+k) u) (r : 4≤u.length)
    (p : examine l (head b/2^k%2^(l+2)) [] u v=true) : Future x (n+k+(l+2)) v := by
  have t : Window x (n+k) (l+2) (Nat.testBit (head b/2^k%2^(l+2))) := by
    intro j hj
    rw [Nat.add_assoc,h _ (by omega),Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,
      Nat.testBit_div_two_pow,Nat.add_comm k j]
  rw [past_irrelevant r _ _ _ (trace x (n+k) 4)] at p
  exact examine_ok (n:=n+k) (l:=l) (by omega) t rfl f p

def header (b : Bool) (s : Tape) := Rec.concat (head b).testBit 40 (Repeat.unscan lead s)

theorem pin (b : Bool) (s : Tape) (j : Nat) :
    header b s j=if j=0 then !b else header false s j := by
  have q : ∀j : Fin 40, (head b).testBit j.val=
      if j.val=0 then !b else (head false).testBit j.val := by cases b <;> decide +kernel
  rw [header,header,Rec.concat,Rec.concat]
  by_cases l : j<40
  · rw [if_pos l,if_pos l]
    exact q ⟨j,l⟩
  rw [if_neg l,if_neg l,if_neg (by omega : j≠0)]

theorem classify (hn : 2≤n) (h : Meter.State x n (armed i) (skew i))
    (d : drop x n=header b s) :
    Mark (steps x 32) (n+40) (mark b i) ∧ drop (steps x 32) (n+40)=s := by
  have p : Future x n (source i) := by
    apply h.initial.future.join
    rw [List.length_reverse,stack,train_size]
    exact h.launch.future
  obtain ⟨w,z⟩ := Stage.unpack d
  obtain ⟨a,c,r,t,u,v⟩ := test b i
  have e := segment (k:=0) (l:=12) (v:=splitA b i) w hn (by decide) p c
    (by rw [Nat.pow_zero,Nat.div_one];exact a)
  have g := segment (k:=14) (l:=12) w hn (by decide) e t r
  have y := segment (k:=28) (l:=10) w hn (by decide) g v u
  obtain ⟨m,q⟩ := Live.split y
  exact ⟨⟨q⟩,by rw [Repeat.before,show trace (steps x 32) (n+40) 32=lead from m,z,Repeat.packed]⟩

end Field.Pair.BoundaryPulse

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
