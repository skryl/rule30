import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayHold
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryContact

/-!
The raw bit at age nine selects the label returned by the 240-ray plate.
The first nine trits seen by the next field do not depend on that bit.
We may therefore splice the edited experiment at age nine and prove
restoration of the entire unread field after the remaining 159 ticks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s y : Tape} {n i j k l m r t : Nat} {b d u : Bool}

def alter (x : Tape) (n : Nat) (u : Bool) : Tape :=
  fun k => if k=n+10 then u else x k

def paused (x : Tape) (n : Nat) (u : Bool) := alter (steps x 9) n u

private def recent (b : Bool) := ((prolonged (!b)).take 9).reverse
private def later (b : Bool) := (prolonged (!b)).drop 9
private def pre := digits "200212201"
private def post := digits "220200212201220"
private def frame9 (b : Bool) := Rotor.roll 34 0x3e2ea3e28 (source b) 9

private theorem frame (h : Mark x n (prolonged (!b))) (p : drop x n=tape latch s) :
    Window (steps x 9) n 34 (frame9 b).testBit := by
  have e := (Horizon.exact_word _).mpr h.future
  obtain ⟨k,a⟩ := Nat.exists_eq_add_of_le (show 9≤(prolonged (!b)).length by cases b <;> decide)
  rw [a] at e
  have w : Window x n 34 (Nat.testBit 0x3e2ea3e28) := by
    have t : ∀i : Fin 34,tape latch Switch.zero i.val=Nat.testBit 0x3e2ea3e28 i.val := by
      decide +kernel
    intro i l
    exact (congrFun p i).trans ((Prime.early latch s Switch.zero i (show i<240 from by omega)).trans
      (t ⟨i,l⟩))
  exact Rotor.rolled (by decide : 2≤34) w e.split.1

theorem bit (h : Mark x n (prolonged (!b))) (p : drop x n=tape latch s) :
    steps x 9 (n+10)=b := by
  have t : ∀b,(frame9 b).testBit 10=b := by decide +kernel
  exact (frame h p 10 (by decide)).trans (t b)

theorem same (h : Mark x n (prolonged (!b))) (p : drop x n=tape latch s) :
    paused x n b=steps x 9 := by
  funext i
  simp only [paused,alter]
  split
  · subst i
    exact (bit h p).symm
  rfl

private theorem fields (h : Mark x n (prolonged (!b))) (p : drop x n=tape latch s) (u : Bool) :
    Window (paused x n u) n 14 (localWord b u).testBit ∧
    Window (paused x n u) (n+14) 20 (Nat.testBit 0x9ef3c) := by
  have a : ∀b u,∀i : Fin 14,
      (if i.val=10 then u else (frame9 b).testBit i.val)=(localWord b u).testBit i.val := by
    decide +kernel
  have c : ∀b,∀i : Fin 20,(frame9 b).testBit (14+i.val)=Nat.testBit 0x9ef3c i.val := by
    decide +kernel
  have w := frame h p
  constructor
  · intro i l
    simp only [paused,alter,Nat.add_left_cancel_iff,w i (by omega)]
    exact a b u ⟨i,l⟩
  intro i l
  rw [paused,alter,if_neg (by omega),Nat.add_assoc,w _ (by omega)]
  exact c b ⟨i,l⟩

private theorem input (hn : 2≤n) (h : Mark x n (prolonged (!b))) (u : Bool) :
    trace (paused x n u) n 4=(recent b).take 4 ∧ Future (paused x n u) n (later b) := by
  have v : prolonged (!b)=(recent b).reverse++later b := by cases b <;> rfl
  have f := h.future
  rw [v] at f
  obtain ⟨a,c⟩ := Live.split f
  rw [At] at a
  have d : (recent b).length=9 := by cases b <;> rfl
  rw [d] at a c
  have g (i : Nat) (l : i<n) : steps x 9 i=paused x n u i := by
    rw [paused,alter,if_neg (by omega)]
  refine ⟨?_,Race.Guard.agree hn c g⟩
  have w : trace (paused x n u) n 9=recent b :=
    (Profile.launch (fun i hi => (g i hi).symm) 9).trans ((Profile.launch (x:=steps x 9)
      (y:=steps x 9) (n:=n) (fun _ _ => rfl) 9).symm.trans a)
  rw [show 9=4+5 by rfl,Profile.join] at w
  rw [←w,List.take_append_of_le_length (by rw [Counter.size];omega),List.take_of_length_le (by rw [Counter.size];omega)]

private theorem output (hn : 2≤n) (h : Mark x n (prolonged (!b)))
    (p : drop x n=tape latch s) (u : Bool) :
    trace (steps (paused x n u) 15) (n+34) 15=post.reverse ∧
    Mark (steps (paused x n u) 15) (n+34) (second b u) := by
  obtain ⟨a,c⟩ := input hn h u
  obtain ⟨w,z⟩ := fields h p u
  have f : ∀b u,examine 12 (localWord b u) ((recent b).take 4) (later b) (first b u)=true := by
    decide +kernel
  have g : ∀b u,Trio.cert (first b u) (post++second b u) 18 0x9ef3c=true := by
    decide +kernel
  have k := examine_ok hn w a c (f b u)
  have q := (Trio.cert_ok (by omega) ⟨k⟩ z (g b u)).future
  change Future (paused x n u) (n+34) (post.reverse.reverse++second b u) at q
  obtain ⟨e,v⟩ := Live.split q
  exact ⟨e,⟨v⟩⟩

private theorem before (hn : 2≤n) (h : Mark x n (prolonged (!b)))
    (p : drop x n=tape latch s) (u : Bool) :
    drop (paused x n u) (n+34)=fillTrace pre.reverse (tape rest s) := by
  have d : drop x (n+34)=tape rest s := by
    rw [Rec.split,p]
    exact Prime.tail [0,1] (tape rest s)
  have w : Window x n 34 (Nat.testBit 0x3e2ea3e28) := by
    have t : ∀i : Fin 34,tape latch Switch.zero i.val=Nat.testBit 0x3e2ea3e28 i.val := by
      decide +kernel
    intro i l
    exact (congrFun p i).trans ((Prime.early latch s Switch.zero i (show i<240 by omega)).trans
      (t ⟨i,l⟩))
  have g : ∀b,Trio.cert (prolonged (!b)) pre 32 0x3e2ea3e28=true := by decide +kernel
  have e : trace (steps x 9) (n+34) 9=pre.reverse := (Trio.cert_ok hn h w (g b)).future
  have f : drop (paused x n u) (n+34)=drop (steps x 9) (n+34) := by
    funext i
    rw [drop,paused,alter,if_neg (by omega),drop]
  rw [f,Repeat.before,e,d]

theorem relay (hn : 2≤n) (h : Mark x n (prolonged (!b)))
    (p : drop x n=tape latch s) (u : Bool) :
    Mark (steps (paused x n u) 159) (n+240) (pattern (label u)) ∧
    drop (steps (paused x n u) 159) (n+240)=fillTrace (stack 14) s := by
  obtain ⟨t,f⟩ := output hn h p u
  have d : drop (steps (paused x n u) 15) (n+34)=tape rest (fillTrace (stack 2) s) := by
    rw [Repeat.before,t,before hn h p,←fill_append,show post.reverse++pre.reverse=stack 2 by rfl,
      Weight.waiting]
  obtain ⟨a,m⟩ := (store b u).issue (by omega) f d
  rw [show 159=15+12*12 by rfl,steps_add,show n+240=n+34+206 by omega]
  refine ⟨m,?_⟩
  rw [Repeat.before,show trace _ _ _=stack 12 from a,(store b u).after d,←fill_append]
  rfl

end Field.Pair.Prime.SixPulse.Command

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
