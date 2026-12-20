import Rule30.BobbinRelayRailTwentyThreeParallelFieldSelect
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPin

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The comparison that writes the zero bit has a causal contact.
When the incoming carry has been cleared, the two incoming count
classes agree on the residual trits needed by the adapter. Nine
ticks into the comparison, one bit of the plate alone chooses the
next carry. This module identifies the natural plate state.
-/

namespace Field.Select
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def signal : Trace := digits "212100202"
def three : Trace := digits "100"
def stateWord (v : Bool) : Nat := if v then 0x51b else 0x51a
def continueAt (s : Tape) := Repeat.unscan three (prefixTape finish (reserve 3 s))

structure Setup (y : Tape) (n : Nat) (s : Tape) (v : Bool) : Prop where
  pulses : Future y n [hot,hot]
  board : Window y n 16 (stateWord v).testBit
  tape : drop y (n+16)=continueAt s

variable {x y s : Tape} {n i : Nat} {v : Bool}

theorem headTwo (h : Running x n i false) :
    trace (steps x 9) n 9=((firstTrace false (i==0)).take 9).reverse ∧
      Future (steps x 9) n [hot,hot] := by
  have f := headTrace h
  let t := ((firstTrace false (i==0)).take 9).reverse
  have z : (firstTrace false (i==0))=t.reverse++(firstTrace false (i==0)).drop 9 := by
    unfold t;rw [List.reverse_reverse,List.take_append_drop]
  have l : t.length=9 := by unfold t;cases (i==0) <;> rfl
  rw [z] at f
  obtain ⟨p,d⟩ := Live.split f
  rw [At,l] at p
  rw [l] at d
  have e : Mark (steps x 9) n [hot,hot] := by
    apply truncate (u:=(firstTrace false (i==0)).drop 9) ⟨d⟩
    cases (i==0)
    · exact ⟨[cold],rfl⟩
    · exact ⟨[],rfl⟩
  exact ⟨p,e.future⟩

theorem natural (hn : 2≤n) (h : Running x n i false) (d : drop x n=load true s) :
    Setup (steps x 9) n s (!(i==0)) := by
  obtain ⟨w,r⟩ := Stage.unpack d
  have q := certified true false (i==0)
  have l : 4≤(firstTrace false (i==0)).length := by cases (i==0) <;> decide
  rw [past_irrelevant l _ _ _ (trace x n 4)] at q
  have u := examine_ok (l:=14) hn w rfl (headTrace h) q
  have a : Future x (n+16) (signal.reverse ++ (three.reverse ++ code true (i==0))) := u
  have g : trace (steps x 9) (n+16) 9=signal := (Live.split a).1
  obtain ⟨p,t⟩ := headTwo h
  refine ⟨t,?_,?_⟩
  · intro j hj
    change drop (steps x 9) n j=_
    rw [Repeat.before,p]
    have e := fillLocalMany (x:=drop x n) (y:=(key true).testBit) w
      ((firstTrace false (i==0)).take 9).reverse j hj
    rw [Repeat.many_ok] at e
    have y (z : Bool) (k : Fin 16) :
        (Repeat.manyBits ((firstTrace false z).take 9).reverse (key true)).testBit k.val=
          (stateWord (!z)).testBit k.val := by decide +revert +kernel
    exact e.trans (y _ ⟨j,hj⟩)
  · rw [Repeat.before,g,r]
    change fillTrace signal (Repeat.unscan signal (continueAt s))=continueAt s
    rw [Repeat.packed]

theorem change (h : Setup y n s v) (b : Bool) (hn : 2≤n) :
    Setup (RingScan.replace y n b) n s b := by
  refine ⟨Race.Guard.agree hn h.pulses (fun j l => (if_neg (by omega : j≠n)).symm),?_,?_⟩
  · intro j l
    have u (a b : Bool) (k : Fin 16) :
        (if k.val=0 then b else (stateWord a).testBit k.val)=(stateWord b).testBit k.val := by
      decide +revert +kernel
    simp only [RingScan.replace,h.board _ l,Nat.add_right_eq_self]
    exact u v b ⟨j,l⟩
  · funext j
    rw [drop,RingScan.replace,if_neg (by omega)]
    exact congrFun h.tape j

end Field.Select

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
