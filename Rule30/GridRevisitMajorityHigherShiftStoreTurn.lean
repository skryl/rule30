import Rule30.GridRevisitMajorityHigherShiftStoreLiteral

/-!
A binary register moves across four eastward rays in thirteen
ticks. Halfway, a generated cell selects the identity or negation
of a two-bit operand. The operation resets the incoming port for
another register move or any supplied continuation.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Turn
open Diagonal (Digit Tape)
open Diagonal.Packets (readAt)
open Fan (Data Loaded feed evolve Supply prepend across)
open LampStop.Borrow.Plate (Band)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option Elab.async false

def pair (a b : Bool) : Data := ⟨7,4+26*a.toNat+64*b.toNat⟩
def gate (a b c : Bool) : Data := ⟨6,
  2*(!a).toNat+4*(!(a && b)).toNat+8*a.toNat+16*c.toNat+32*(!(a ^^ b)).toNat⟩
def value (a b c : Bool) := if a then !b else c
def start := Register.pulses "3223213"
def edge := LampStop.Borrow.Plate.word 2 3
def four := Register.pulses "3333"
def close := edge++four
def stage (f : Tape) := prepend start (across edge (prepend four f))

structure State (x : Row) (p : Int) (a b : Bool) (f : Tape) : Prop where
  data : Loaded x p (pair a b)
  stock : readAt x (p-1)=f

structure Ready (x : Row) (p : Int) (a b c : Bool) (f : Tape) : Prop where
  data : Loaded x p (gate a b c)
  stock : Supply x p close f

theorem times : start.length=7 ∧ edge.length=2 ∧ close.length=6 := by decide +kernel
theorem beginGate : ∀a b : Bool,let z := feed (pair a b) start
    10≤z.width ∧ z.bits &&& 1023=12+16*(gate a b b).bits := by decide +kernel
theorem endGate : ∀a b c : Bool,let z := feed (gate a b c) close
    7≤z.width ∧ z.bits &&& 127=(pair (!a) (value a b c)).bits := by decide +kernel
theorem edgeBits : ∀(a b : Bool) (i : Fin 4),
    (feed (pair a b) start).bits.testBit (3-i.val)=(3:Nat).testBit i.val := by decide +kernel
theorem exposed : ∀(a b : Bool) (i : Fin 6),
    (feed (pair a b) start).bits.testBit (4+i.val)=(gate a b b).bits.testBit i.val := by decide +kernel
theorem returned : ∀(a b c : Bool) (i : Fin 7),
    (feed (gate a b c) close).bits.testBit i.val=
      (pair (!a) (value a b c)).bits.testBit i.val := by decide +kernel

variable {x : Row} {p : Int} {a b c : Bool} {f : Tape}

theorem State.enter (h : State x p a b (stage f)) :
    Ready (run x 7) (p-3) a b b f := by
  have u : Supply x p start (across edge (prepend four f)) := h.stock
  have y := evolve h.data u.first
  have g := u.later
  rw [times.1,show (↑(7:Nat):Int)=7 by rfl] at y g
  have l : 10≤(feed (pair a b) start).width := (beginGate a b).1
  have d : Band (run x 7) (p-3) 2 3 := by
    intro i e
    rw [LampStop.Borrow.Plate.cell,show p-3-1-↑i=p-7+↑(3-i:Nat) by omega,y _ (by omega)]
    exact edgeBits _ _ ⟨i,e⟩
  have k : LampStop.Borrow.Reads (run x 7) (p-7+2*↑edge.length-1) 0 edge := by
    rw [times.2.1,show p-7+2*↑(2:Nat)=p-3 by omega]
    exact d.read
  have z := Fan.hand k g
  rw [times.2.1,show p-7+2*↑(2:Nat)=p-3 by omega] at z
  refine ⟨?_,?_⟩
  · intro i e
    change i<6 at e
    rw [show p-3+↑i=p-7+↑(4+i:Nat) by omega,y _ (by omega)]
    exact exposed a b ⟨i,e⟩
  rw [Supply,close,Fan.joined]
  exact z

theorem Ready.finish (h : Ready x p a b c f) :
    State (run x 6) (p-6) (!a) (value a b c) f := by
  have y := evolve h.data h.stock.first
  have g := h.stock.later
  rw [times.2.2,show (↑(6:Nat):Int)=6 by rfl] at y g
  refine ⟨?_,g⟩
  intro i e
  change i<7 at e
  rw [y _ (Nat.lt_of_lt_of_le e (endGate a b c).1)]
  exact returned _ _ _ ⟨i,e⟩

theorem State.advance (h : State x p a b (stage f)) :
    State (run x 13) (p-9) (!a) (b ^^ a) f := by
  have y := h.enter.finish
  rw [←run_add,show p-3-6=p-9 by omega,show value a b b=(b ^^ a) by cases a <;> cases b <;> rfl] at y
  exact y

theorem State.bits (h : State x p a b f) :
    x (p+1)=a ∧ x (p+6)=b := by
  have u := h.data 1 (by change 1<7;decide)
  have v := h.data 6 (by change 6<7;decide)
  rw [Int.natCast_one] at u
  rw [show (↑(6:Nat):Int)=6 by rfl] at v
  rw [u,v]
  cases a <;> cases b <;> decide

theorem Ready.bits (h : Ready x p a b c f) :
    x (p+1)=(!a) ∧ x (p+2)=(!(a && b)) ∧ x (p+3)=a ∧
      x (p+4)=c ∧ x (p+5)=(!(a ^^ b)) := by
  have val : ∀(a b c : Bool),
      (gate a b c).bits.testBit 1=(!a) ∧ (gate a b c).bits.testBit 2=(!(a && b)) ∧
      (gate a b c).bits.testBit 3=a ∧ (gate a b c).bits.testBit 4=c ∧
      (gate a b c).bits.testBit 5=(!(a ^^ b)) := by decide +kernel
  have g (i : Nat) (e : i<6) := h.data i e
  simpa [←g 1 (by decide),←g 2 (by decide),←g 3 (by decide),←g 4 (by decide),←g 5 (by decide)]
    using val a b c

def change (x : Row) (p : Int) (d : Bool) := HiddenTile.Relay.put x (p+4) d

theorem Ready.change (h : Ready x p a b c f) (d : Bool) :
    Ready (Turn.change x p d) p a b d f := by
  have same : ∀(a b c d : Bool) (i : Fin 6),
    (gate a b d).bits.testBit i.val=
      (if i.val=4 then d else (gate a b c).bits.testBit i.val) := by decide +kernel
  refine ⟨?_,?_⟩
  · intro i e
    change i<6 at e
    have k := same a b c d ⟨i,e⟩
    dsimp only at k
    rw [k,←h.data i e,Turn.change,HiddenTile.Relay.put]
    split <;> split <;> first | rfl | omega
  have g : ∀i<p,Turn.change x p d i=x i := by
    intro i e;rw [Turn.change,HiddenTile.Relay.put,if_neg (by omega)]
  rw [Supply,Fan.leftRead g]
  exact h.stock

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Turn
