import Rule30.GridRevisitVisitQuadPulseTrace

/-!
A receiver for the actual Toffoli wire. The first 39 cells supply a signal and the remaining 77 advance to the assignment time. Their initial settings use two independent operand sites.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Switch
open Field.Link

def header (b c : Bool) := repr b c true false ||| (0x200acb373d98c2f1555 <<< 42)
def aft (c : Bool) := c.toNat+2+(0x200acb373d98c2f1555 <<< 3)
def pilot := (digits "2222212121200121200212212002121222121220001220").reverse
def prior := (digits "12202122212012202002120202122202121220212122202121").reverse
def finish := parse "10000"
def inlet (s : Tape) := Repeat.unscan prior (prefixTape finish (reserve 4 s))
def rest (s : Tape) := Repeat.unscan pilot (inlet s)
def board (b c : Bool) (s : Tape) := Rec.concat (header b c).testBit 116 (rest s)

def drive (h b : Bool) := (digits (
  if b then (if h then "2200122012202122121202021222121212200020202020" else "2200122012202122121202021222121212200020202021")
  else "0122201220121200202121212000202020122212121212")).reverse

def inputTrace (h b : Bool) := digits (
  if b then (if h then "20122201221200" else "2212012220")
  else (if h then "12200122002122" else "0021220012"))

def entering (h b : Bool) := (drive h b).reverse ++ inputTrace h b

def code (b c z : Bool) :=
  (if b then (if c then 0xe6f23138e5f5c407f6c else 0xe6f23138e5f78b925e4)
  else (if c then 0xe6f23138e5f663f2f2e else 0xe6f23138e5f6edf8432)) + z.toNat

variable {x s : Tape} {n m l w : Nat} {a t : Trace} {b c h : Bool}

theorem check (h b : Bool) :
    examine 7 (if b then 0x126 else 0x26) [] (Route.t3 h) (entering h b)=true := by
  cases h <;> cases b <;> decide +kernel

theorem checkPrior (h b c : Bool) :
    examine 75 (aft c) [] (entering h b) pilot.reverse=true := by
  cases h <;> cases b <;> cases c <;> decide +kernel

theorem codeOk (h b c : Bool) :
    Repeat.manyBits (drive h b) (aft c) % 2^77=code b c (writeC h b c) := by
  cases h <;> cases b <;> cases c <;> decide +kernel

private theorem shift (hn : 2≤n) (q : Window x n 116 (header b c).testBit)
    (f : Future x (n+m) a) (u : examine l w [] a t=true) (e : 4≤a.length)
    (r : m+(l+2)≤116)
    (s : ∀j : Fin (l+2),(header b c).testBit (m+j.val)=w.testBit j.val) :
    Future x (n+m+(l+2)) t := by
  have g : Window x (n+m) (l+2) w.testBit := by
    intro j k
    rw [Nat.add_assoc,q _ (by omega)]
    exact s ⟨j,k⟩
  rw [past_irrelevant e _ _ _ (trace x (n+m) 4)] at u
  exact examine_ok (by omega) g rfl f u

theorem future (hn : 2≤n) (q : Window x n 116 (header b c).testBit)
    (f : Future x n (edge h)) : Future x (n+39) (entering h b) := by
  have a := shift (m:=0) hn q f (Route.check1 h) (by cases h <;> decide) (by decide)
    (by cases b <;> cases c <;> decide +kernel)
  have d := shift (m:=6) hn q a (Route.check2 h) (by cases h <;> decide) (by decide)
    (by cases b <;> cases c <;> decide +kernel)
  have g := shift (m:=18) hn q d (Route.check3 h) (by cases h <;> decide) (by decide)
    (by cases b <;> cases c <;> decide +kernel)
  exact shift (m:=30) hn q g (check h b) (by cases h <;> decide) (by decide)
    (by cases b <;> cases c <;> decide +kernel)

theorem role (b c : Bool) (s : Tape) : Low (board b c s) (repr b c true false) := by
  have e : ∀b c : Bool, ∀j : Fin 42,
      (header b c).testBit j.val=(repr b c true false).testBit j.val := by
    decide +kernel
  exact fun j l => (if_pos (by omega : j<116)).trans (e b c ⟨j,l⟩)

theorem independent (b c : Bool) (s : Tape) (j : Nat) :
    board b c s j=if j=38 then b else if j=39 then c else board false false s j := by
  have m : ∀b c : Bool,∀r : Fin 116,(header b c).testBit r.val=
      if r.val=38 then b else if r.val=39 then c else (header false false).testBit r.val := by
    decide +kernel
  by_cases l : j<116
  · rw [board,board,Rec.concat,Rec.concat,if_pos l,if_pos l]
    exact m b c ⟨j,l⟩
  rw [board,board,Rec.concat,Rec.concat,if_neg l,if_neg l,if_neg (by omega),if_neg (by omega)]

end Quad.Pulse.Switch

end Rule30.Grid.Revisit.Visit
