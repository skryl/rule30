import Rule30.TwoFiveAddWord
import Rule30.DoubleTapePentRewriteStream

/-!
An arbitrary-width packet adder issued by a single live command.
The returned phase is low precisely on overflow. Both arithmetic
inputs are observed from the row, as is the entire sum.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Adder
open Two.Feedback
open Five.Add (Column)
open Five.Add.Word (samples sum)
open Rewrite (Signal Pass)
set_option Elab.async false

def op (k : Nat) (w : List Column) : Pass := ⟨k,false,Five.Add.Word.device w⟩
def phase (b : Bool) := Rewrite.phase (!b)
def time (k n : Nat) := 3209+11*k+730*n
def front (x : Row) (k : Nat) := port (Rewrite.offset (run x (k+1)) k) 5
def atBit (x : Row) (k i : Nat) := Recurrent.frame (front x k) (10*i)
def date (k i : Nat) := k+148+130*i
def site (k i : Nat) : Int := -65-↑k-60*↑i
def read (x : Row) (k : Nat) (f : Row → Bool) (n : Nat) := samples (front x k) f n

structure Ready (x : Row) (k : Nat) (w : List Column) (y : Row) (b : Bool) : Prop where
  lower : Down x ((op k w).make y)
  signal : Signal x (!b)

theorem period (k : Nat) (w : List Column) : (op k w).period=time k w.length := by
  unfold op Pass.period time
  simp only [Five.Add.Word.cost]
  omega

theorem drift (k : Nat) (w : List Column) : (op k w).drift=188+k+60*w.length := by
  unfold op Pass.drift
  simp only [Five.Add.Word.cost]
  omega

theorem launch (b : Bool) : Rewrite.packet (!b)=Five.Add.Write.label b := by cases b <;> rfl

theorem back (b : Bool) : decode (Five.Add.Write.label b)=phase b := by cases b <;> rfl

theorem response (k : Nat) (w : List Column) (b : Bool) :
    (op k w).next (!b)=phase (Five.Add.Word.carry w b) := by
  rw [Pass.next,Pass.output,op]
  simp only [Bool.false_xor,launch,Five.Add.Word.action,back]

theorem active (b : Bool) : Rewrite.active (phase b)=(!b) := Rewrite.active_phase _

variable {x y : Row} {k : Nat} {u : Column} {w l r : List Column} {b : Bool}

theorem Ready.live (h : Ready x k w y b) :
    Five.Add.Word.Active w (front x k) (supply (op k w).drift y) b := by
  have a := (Pass.natural (p:=op k w) h.lower h.signal).issued
  rw [show (op k w).digit=false by rfl,Bool.false_xor,launch] at a
  exact a

theorem Ready.sent (h : Ready x k w y b) :
    Down (run x (time k w.length)) y ∧ Mode (run x (time k w.length)) (phase (Five.Add.Word.carry w b)) := by
  have a := Pass.send (p:=op k w) h.lower h.signal
  rwa [response,period] at a

theorem Ready.next (h : Ready x k w y b) :
    Signal (run x (time k w.length)) (!(Five.Add.Word.carry w b)) := Rewrite.at_phase h.sent.2

theorem Ready.measured (h : Ready x k w y b) :
    read x k Five.Add.left w.length=Five.Add.Word.xBits w ∧
    read x k Five.Add.right w.length=Five.Add.Word.yBits w ∧
    read x k Five.Add.result w.length=sum w b := h.live.wires

theorem Ready.total (h : Ready x k w y b) :
    Five.PairLatch.value (read x k Five.Add.result w.length)=
      Five.Add.Word.total w b%2^w.length ∧
    (run x (time k w.length) (-2)=false ↔ 2^w.length≤Five.Add.Word.total w b) := by
  rw [h.measured.2.2,Five.Add.Word.low,h.next.1,←Five.Add.Word.overflow]
  simp

theorem Ready.column (h : Ready x k (l++u::r) y b) :
    Five.Add.Word.Active (u::r) (atBit x k l.length) (supply (op k (l++u::r)).drift y) (Five.Add.Word.carry l b) :=
  Five.Add.Word.Active.advance (w:=l) (v:=u::r) h.live

theorem translate (x : Row) (k i n : Nat) (j : Int) :
    run (atBit x k i) n j=run x (k+66+130*i+n) (j-32-↑k-60*↑i) := by
  rw [atBit,front,port,Three.Cards.port,←Recurrent.frame_add]
  unfold Recurrent.frame
  rw [Recurrent.translate,←run_add,
    show shift (Rewrite.offset (run x (k+1)) k) (-2)=(fun j => run x (k+1) (j-(2+↑k))) by
      funext j;unfold shift Rewrite.offset;congr 1;omega,
    Recurrent.translate,←run_add]
  congr 1 <;> omega

theorem Ready.digits (h : Ready x k (l++u::r) y b) :
    let i := l.length
    let z := Five.Add.Word.carry l b
    run x (k+92+130*i) (-45-↑k-60*↑i)=(!u.x) ∧
    run x (k+97+130*i) (-40-↑k-60*↑i)=(u.x ^^ z) ∧
    run x (k+144+130*i) (-69-↑k-60*↑i)=u.y ∧
    run x (date k i) (site k i)=u.total z := by
  have a := h.column.head
  obtain ⟨p,q,f,_⟩ := Column.digits a
  have t := Column.answer a
  rw [Five.Add.left,translate] at p
  rw [Five.Add.pivot,translate] at q
  rw [Five.Add.right,translate] at f
  rw [Five.Add.result,translate] at t
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [←p,Bool.not_not]
    refine congr (congrArg (run x) ?_) ?_ <;> omega
  · rw [←q]
    refine congr (congrArg (run x) ?_) ?_ <;> omega
  · rw [←f]
    refine congr (congrArg (run x) ?_) ?_ <;> omega
  rw [←t]
  refine congr (congrArg (run x) ?_) ?_ <;> simp only [date,site] <;> omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Adder
