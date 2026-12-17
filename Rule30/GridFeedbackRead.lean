import Rule30.GridFeedbackProgram
import Rule30.GridMemorySchedule

/-!
Continue the same programmed tape with alternating switches and
data. A late enable bit at a fixed date distinguishes arbitrary
pairs of data words for a suitable common switch word. The
program and its five raw inputs remain unchanged.
-/
namespace Rule30.Grid.Feedback.Read
open Logic (Ternary)
open Chain (Five row)
open Wire (Digits)
open Wire.Head (differs)
open Interleaved (mix raw bounded)
open Transit.Integrals (flip)

def initial (g : Ternary) (h : Five) (w : Digits) :=
  Logic.tape Chain.table 65 (Chain.lane g h) 0 w

def prefixBit (g : Ternary) (h : Five) (i : Nat) := initial g h (fun _ => false) i

def data (g : Ternary) (h : Five) (x : Digits) : Digits := fun i =>
  if i<33 then prefixBit g h (2*i+1) else x (i-33)

def switches (g : Ternary) (h : Five) (y : Digits) : Digits := fun i =>
  if i<33 then prefixBit g h (2*i) else y (i-33)

theorem early (g : Ternary) (h : Five) (w : Digits) (i : Nat) (l : i<66) :
    initial g h w i=prefixBit g h i := by
  simp only [initial,prefixBit,Logic.tape,if_pos (show i≤65 by omega)]

theorem after (g : Ternary) (h : Five) (w : Digits) (i : Nat) :
    initial g h w (66+i)=w i := by
  simp [initial,Logic.tape,show ¬66+i=0 by omega,show ¬66+i≤65 by omega,show 66+i-65-1=i by omega]

theorem woven (g : Ternary) (h : Five) (x y : Digits) :
    initial g h (mix x y)=mix (data g h x) (switches g h y) := by
  funext i
  by_cases b : i%2=1
  · rw [show i=2*(i/2)+1 by omega,Interleaved.odd,data]
    split
    · exact early _ _ _ _ (by omega)
    rw [show 2*(i/2)+1=66+(2*(i/2-33)+1) by omega,after,Interleaved.odd]
  rw [show i=2*(i/2) by omega,Interleaved.even,switches]
  split
  · exact early _ _ _ _ (by omega)
  rw [show 2*(i/2)=66+2*(i/2-33) by omega,after,Interleaved.even]

theorem moved (g : Ternary) (h : Five) {x z : Digits} {i : Nat} (d : differs x z i) :
    differs (data g h x) (data g h z) (33+i) := by
  constructor
  · simp only [data,if_neg (show ¬33+i<33 by omega),show 33+i-33=i by omega]
    exact d.1
  intro j l
  unfold data
  split
  · rfl
  exact d.2 _ (by omega)

/-- The data width is n+1. At this date the last data position
first reaches site 3. The next switch first reaches site 2. -/
def date (n : Nat) := 79+2*n

def live (g : Ternary) (h : Five) (n : Nat) (x y : Digits) :=
  run (row g h (mix x y)) (date n)

def decision (g : Ternary) (h : Five) (n : Nat) (x y : Digits) :=
  Logic.awake (live g h n x y)

theorem real (g : Ternary) (h : Five) (n : Nat) (x y : Digits) :
    let z := live g h n x y
    let a := turn (Chain.header g) 0 (Chain.stream g h (mix x y)) (15+n)
    z=a ∧ decision g h n x y=reuse z ∧
      run (row g h (mix x y)) (date n+2) 1=
        (z (-1) ^^ (decision g h n x y && (z 1 ^^ !z 0))) := by
  dsimp only
  refine ⟨?_,(reuse_test _).symm,?_⟩
  · rw [live,turn,show tick (15+n)=date n by unfold tick date;omega]
    rfl
  rw [run_add]
  exact register _

theorem visible (g : Ternary) (h : Five) (n : Nat) (x y : Digits) :
    live g h n x y 3=Interleaved.raw 0 (Logic.packet 0) 3 (date n) (data g h x) (switches g h y) := by
  rw [live,Chain.installed,Interleaved.raw,←woven]
  rfl

theorem toggle (g : Ternary) (h : Five) (n : Nat) (x y : Digits) :
    (decision g h n x y ^^ decision g h n x (flip y (n+1)))= !live g h n x y 3 := by
  have d : differs (initial g h (mix x y)) (initial g h (mix x (flip y (n+1))))
      (66+2*(n+1)) := by
    constructor
    · rw [after,after,Interleaved.even,Interleaved.even,Transit.Integrals.flip,if_pos rfl]
      exact (show ∀ a : Bool,a≠ !a by decide) _
    intro j l
    by_cases e : j<66
    · rw [early _ _ _ _ e,early _ _ _ _ e]
    rw [show j=66+(j-66) by omega,after,after,←Interleaved.toggle,Transit.Integrals.flip,
      if_neg (by omega)]
  have f : Rightmost (live g h n x y) (live g h n x (flip y (n+1))) 2 := by
    have r := (Wire.Beat.difference (Wire.Stream.tail 0 (Logic.packet 0) d)).after (date n)
    rw [show -↑(Wire.Stream.beginTime 0+(66+2*(n+1)))+↑(date n)=(2:Int) by
      rw [show Wire.Stream.beginTime 0=9 from rfl,date];omega] at r
    rw [live,live,Chain.installed,Chain.installed]
    exact r
  rw [decision,decision,Logic.awake,Logic.awake,←f.2 3 (by decide)]
  exact (show ∀ a b c : Bool,a≠b → ((a || c) ^^ (b || c))= !c by decide) _ _ _ f.1

end Rule30.Grid.Feedback.Read
