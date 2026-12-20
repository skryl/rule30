import Rule30.BobbinLogicTailBoundaryPulsePostLive

/-! Two independently encoded Boolean operands in disjoint regions.
The three unmatched codes preserve the periodic drive. A matching
pair interrupts the drive and writes a genuine marker. Unmatched
codes also transport an arriving countdown fence. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

namespace Request
open TwentyThree.ArrayBit.Parallel.Ripple (history)

structure Op where
  a : Bool
  b : Bool
  deriving DecidableEq, Repr

def hit (o : Op) := o.a && o.b
def firstCode (a : Bool) : Nat := if a then 0x118ba8 else 0xa3e28
def secondCode (b : Bool) : Nat := if b then 0x7c5d47c else 0x7c51f17
def bridge : Nat := 0x3e28f8a3e28f8a3e2ea3e28f8a3e28
def code (o : Op) : Nat :=
  firstCode o.a ||| (secondCode o.b <<< 21) ||| (bridge <<< 48)
def load (o : Op) (s : Tape) := Rec.concat (code o).testBit 166 s

theorem separate (o : Op) (s : Tape) (j : Fin 166) :
    load o s j.val=if j.val<21 then (firstCode o.a).testBit j.val
    else if j.val<48 then (secondCode o.b).testBit (j.val-21)
    else bridge.testBit (j.val-48) := by
  rw [load,Rec.concat,if_pos j.isLt]
  have e : ∀a b : Bool,∀i : Fin 166,
      (code ⟨a,b⟩).testBit i.val=if i.val<21 then (firstCode a).testBit i.val
      else if i.val<48 then (secondCode b).testBit (i.val-21)
      else bridge.testBit (i.val-48) := by decide +kernel
  exact e o.a o.b j

variable {x s : Tape} {n k : Nat} {o : Op}

theorem clear (p : hit o=false) : Steady history history (code o) 166 := by
  obtain ⟨a,b⟩ := o
  cases a <;> cases b <;> try contradiction
  all_goals apply Twin.steady <;> decide +kernel

theorem restore (p : hit o=false) (h : Distance x n k) (d : drop x n=load o s) :
    Window (steps x (12*k)) n 166 (code o).testBit := by
  intro i l
  change drop (steps x (12*k)) n i=_
  rw [Repeat.before,show trace _ _ _=_ from h]
  exact (fillLocalMany (x:=drop x n) (y:=(code o).testBit)
    (Stage.unpack d).1 _ _ l).trans ((clear p).still k i l)

theorem pass (p : hit o=false) (h : Distance x n k) (d : drop x n=load o s) :
    Distance x (n+166) k := by
  have f := (clear p).periods (restore p h d) k
    (by rw [Fifteen.At,train_size];exact h)
  rw [Fifteen.At,train_size] at f
  exact f

theorem fire (hn : 2≤n) (p : hit o=true) (h : Distance x n 8)
    (d : drop x n=load o s) : Running x (n+166) 7 true := by
  have z : examine 164 (code o) [] (stack 8).reverse
      ((stack 7).reverse++Field.register true)=true := by
    obtain ⟨a,b⟩ := o
    cases a <;> cases b <;> first | contradiction | decide +kernel
  rw [past_irrelevant (by decide : 4≤(stack 8).reverse.length) _ _ _ (trace x n 4)] at z
  obtain ⟨f,m⟩ := Live.split (examine_ok (l:=164) hn (Stage.unpack d).1 rfl h.future z)
  rw [Fifteen.At,stack,train_size] at f
  rw [stack,train_size] at m
  exact ⟨f,⟨m⟩⟩

theorem catchFence (hn : 2≤n) (p : hit o=false) (h : Mark x n fence)
    (d : Window x n 166 (code o).testBit) : Running x (n+166) 9 true := by
  have z : examine 164 (code o) [] fence
      ((stack 9).reverse++Field.register true)=true := by
    obtain ⟨a,b⟩ := o
    cases a <;> cases b <;> first | contradiction | decide +kernel
  rw [past_irrelevant (by decide : 4≤fence.length) _ _ _ (trace x n 4)] at z
  obtain ⟨f,m⟩ := Live.split (examine_ok (l:=164) hn d rfl h.future z)
  rw [Fifteen.At,stack,train_size] at f
  rw [stack,train_size] at m
  exact ⟨f,⟨m⟩⟩

end Request
end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
