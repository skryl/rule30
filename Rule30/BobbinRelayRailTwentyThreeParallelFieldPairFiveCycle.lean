import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveSwap

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
After a uniform one-place rotation a 58-ray head separates the extra pulse from its former marker. All five states arrive at the same cut after 144 ordinary ticks.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Five
open Link

variable {x s : Tape} {n : Nat} {j : Fin 5}

def cycle : Map
  | 0 => 1
  | 1 => 0
  | 2 => 4
  | 3 => 2
  | _ => 3

namespace Cycle

def turn : Map
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 0
  | _ => 4

def tag (j : Digit) := if j=4 then pair 0 else pair j
def incoming (j : Digit) := (stack (count j)).reverse ++ label (tag j)
def word : Nat := 0x1154d4675cca82b
def lead := (digits "120200121202021200202020122212122000").reverse

def first : Digit → Trace
  | 0 => digits "212121212222012212"
  | 1 => digits "212121212222120121212020"
  | 2 => digits "21212121222202121212"
  | 3 => digits "21212121222222212"
  | _ => digits "2121212122221200212122121212"

def second : Digit → Trace
  | 0 => digits "12122120121212122012221212212"
  | 1 => digits "1212212012121212201220021202000202"
  | 2 => digits "1212212012121212201221200212"
  | 3 => digits "12122120121212122012220121212"
  | _ => digits "12122120121212122012201212120202020200"

def third : Digit → Trace
  | 0 => digits "2121222222021202021201212121221212121212"
  | 1 => digits "2121222222021202021201212121212212121212001212"
  | 2 => digits "212122222202120202120121212122012201220"
  | 3 => digits "2121222222021202021201212121222021220012"
  | _ => digits "21212222220212020212012121212121212220122000202020"

def mark : Digit → Trace
  | 0 => digits "202001220"
  | 1 => digits "202012202121"
  | 2 => digits "20200212220"
  | 3 => digits "20200002122121"
  | _ => digits "2020202"

theorem test : ∀i : Digit,
    examine 12 (word%2^14) [] (incoming i) (first i)=true ∧
    examine 12 (word/2^14%2^14) [] (first i) (second i)=true ∧
    examine 13 (word/2^28%2^15) [] (second i) (third i)=true ∧
    examine 13 (word/2^43%2^15) [] (third i) (lead.reverse++mark i)=true ∧
    4≤(incoming i).length ∧ 4≤(first i).length ∧ 4≤(second i).length ∧
    4≤(third i).length := by decide +kernel

private theorem segment {k l : Nat} {u v : Trace} (h : Window x n 58 word.testBit)
    (hn : 2≤n) (e : k+(l+2)≤58) (f : Future x (n+k) u) (r : 4≤u.length)
    (p : examine l (word/2^k%2^(l+2)) [] u v=true) : Future x (n+k+(l+2)) v := by
  have t : Window x (n+k) (l+2) (Nat.testBit (word/2^k%2^(l+2))) := by
    intro j hj
    rw [Nat.add_assoc,h _ (by omega),Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,
      Nat.testBit_div_two_pow,Nat.add_comm k j]
  rw [past_irrelevant r _ _ _ (trace x (n+k) 4)] at p
  exact examine_ok (n:=n+k) (l:=l) (by omega) t rfl f p

def preload (s : Tape) := prefixTape Meter.Part.u1.word (reserve 9 s)
def head (s : Tape) := preload (Rec.concat word.testBit 58 (Repeat.unscan lead s))

theorem rotate (hn : 2≤n) (h : State x n j) (d : drop x n=preload s) :
    Future (steps x 108) (n+166) (incoming (turn j)) ∧ drop (steps x 108) (n+166)=s := by
  have e : ∀j : Digit,count j+Meter.Part.u1.gain (pair j)=9+count (turn j) ∧
      Meter.Part.u1.move (pair j)=tag (turn j) := by decide +kernel
  have a := h.through (Meter.Part.correct .u1 (pair j)) hn d
  rw [Meter.Part.shape,show Meter.Part.u1.rays=166 from rfl,(e j).1,(e j).2] at a
  have f := a.delay
  have q : trace (steps x 108) (n+166) 108=stack 9 := a.initial.split.1
  have g : drop x (n+166)=reserve 9 s := endStock d
  refine ⟨?_,by rw [Repeat.before,q,g,reserve,Repeat.packed]⟩
  apply f.initial.future.join
  rw [List.length_reverse,stack,train_size]
  exact f.launch.future

theorem extract (hn : 2≤n) (h : State x n j) (d : drop x n=head s) :
    Mark (steps x 144) (n+224) (mark (turn j)) ∧ drop (steps x 144) (n+224)=s := by
  rw [head] at d
  obtain ⟨f,y⟩ := rotate hn h d
  obtain ⟨w,g⟩ := Stage.unpack y
  obtain ⟨z,r,t,v,p,q,u,k⟩ := test (turn j)
  have p₁ := segment (k:=0) (l:=12) (v:=first (turn j)) w (by omega) (by decide) f p
    (by rw [Nat.pow_zero,Nat.div_one];exact z)
  have p₂ := segment (k:=14) (l:=12) w (by omega) (by decide) p₁ q r
  have p₃ := segment (k:=28) (l:=13) w (by omega) (by decide) p₂ u t
  obtain ⟨e,m⟩ := Live.split (segment (k:=43) (l:=13) w (by omega) (by decide) p₃ k v)
  rw [show 144=108+36 from rfl,steps_add]
  exact ⟨⟨m⟩,by rw [Repeat.before,show trace (steps (steps x 108) 36) (n+224) 36=lead from e,
    g,Repeat.packed]⟩

end Cycle

end Five

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
