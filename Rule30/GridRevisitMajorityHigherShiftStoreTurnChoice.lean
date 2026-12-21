import Rule30.GridRevisitMajorityHigherShiftStoreTurnWatch

/-!
A live bit selects identity or negation modulo four on any supplied
two-bit operand. After fifteen ticks the bit is present as just one
of the six cells needed by the operation. The resulting seven-cell
register accepts an arbitrary next tape.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Turn
open Diagonal (Digit Tape)
open Diagonal.Packets (readAt)
open Fan (Data Loaded feed evolve Supply prepend)
open Word (Line)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option Elab.async false

def operand (a b : Bool) := 0x2541a3ff ^^^
  (if a then 0x2250d0 else 0) ^^^ (if b then 0x212c else 0)
def code (a b : Bool) := LampStop.Borrow.Plate.word 15 (operand a b)
def program (a b : Bool) (f : Tape) := prepend (code a b) (prepend close f)

def picture (a b c : Bool) : Data :=
  ⟨6,(if a then (if b then 38 else 46) else (if b then 44 else 32))+16*c.toNat⟩
def signed (a b c : Bool) := b ^^ (a && !c)
def number (a b : Bool) := a.toNat+2*b.toNat

structure Choice (x : Row) (p : Int) (a b c : Bool) (f : Tape) : Prop where
  data : Loaded x p (picture a b c)
  stock : Supply x p close f

theorem reflects : ∀a b c : Bool,
    number a (signed a b c)=(if c then number a b else (4-number a b)%4) := by decide +kernel
theorem isolated : ∀a b d e : Bool,LampStop.Borrow.Plate.quiet 15 (operand a b) (operand d e)=true :=
  by decide +kernel
theorem masks : (0x2250d0 : Nat) &&& 0x212c=0 := by decide +kernel
theorem size (a b : Bool) : (code a b).length=15 := by simp [code]
theorem leading : ∀a b c : Bool,
    let z := feed (Fan.initial c) (code a b)
    6≤z.width ∧ ∀i : Fin 6,z.bits.testBit i.val=(picture a b c).bits.testBit i.val := by decide +kernel
theorem release : ∀a b c : Bool,
    let z := feed (picture a b c) close
    7≤z.width ∧ ∀i : Fin 7,z.bits.testBit i.val=(pair a (signed a b c)).bits.testBit i.val :=
  by decide +kernel
theorem command : ∀a b c : Bool,(picture a b c).bits.testBit 4=c := by decide +kernel
theorem alone : ∀(a b c d : Bool) (i : Fin 6),
    (picture a b d).bits.testBit i.val=
      (if i.val=4 then d else (picture a b c).bits.testBit i.val) := by decide +kernel

variable {x : Row} {p : Int} {a b c : Bool} {f : Tape}

theorem issue (h : Line x p (false,c) (program a b f)) :
    Choice (run x 15) (p-15) a b c f := by
  have v : Supply x p (code a b) (prepend close f) := h.supply
  have l : LampStop.Borrow.Port x p c (code a b) :=
    ⟨v.first,by simpa [readAt,run] using h.pair⟩
  have d := Fan.openPort l
  have g := v.later
  rw [size,show (↑(15:Nat):Int)=15 by rfl] at d g
  refine ⟨?_,g⟩
  intro i e
  change i<6 at e
  rw [d i (Nat.lt_of_lt_of_le e (leading a b c).1)]
  exact (leading _ _ _).2 ⟨i,e⟩

theorem Choice.bit (h : Choice x p a b c f) : x (p+4)=c := by
  have g := h.data 4 (by change 4<6;decide)
  rw [show (↑(4:Nat):Int)=4 by rfl,command] at g
  exact g

theorem Choice.select (h : Choice x p a b c f) (d : Bool) :
    Choice (change x p d) p a b d f := by
  refine ⟨?_,?_⟩
  · intro i e
    change i<6 at e
    have k := alone a b c d ⟨i,e⟩
    dsimp only at k
    rw [k,←h.data i e,change,HiddenTile.Relay.put]
    split <;> split <;> first | rfl | omega
  have g : ∀i<p,change x p d i=x i := by
    intro i e;rw [change,HiddenTile.Relay.put,if_neg (by omega)]
  rw [Supply,Fan.leftRead g]
  exact h.stock

theorem Choice.finish (h : Choice x p a b c f) :
    State (run x 6) (p-6) a (signed a b c) f := by
  have d := evolve h.data h.stock.first
  have g := h.stock.later
  rw [times.2.2,show (↑(6:Nat):Int)=6 by rfl] at d g
  refine ⟨?_,g⟩
  intro i e
  change i<7 at e
  rw [d i (Nat.lt_of_lt_of_le e (release a b c).1)]
  exact (release _ _ _).2 ⟨i,e⟩

theorem execute (h : Line x p (false,c) (program a b f)) :
    State (run x 21) (p-21) a (signed a b c) f := by
  have z := (issue h).finish
  rw [←run_add,show p-15-6=p-21 by omega] at z
  exact z

theorem diagnostic (h : Line x p (false,c) (program a b f)) :
    run x 15 (p-11)=c ∧
    State (run (toggle (run x 15) (p-11)) 6) (p-21) a (signed a b c ^^ a) f := by
  have z := (issue h).bit
  rw [show p-15+4=p-11 by omega] at z
  have d := ((issue h).select (!c)).finish
  rw [change,show p-15+4=p-11 by omega,show p-15-6=p-21 by omega,
    show signed a b (!c)=(signed a b c ^^ a) by cases a <;> cases b <;> cases c <;> rfl] at d
  refine ⟨z,?_⟩
  rw [toggle,z]
  exact d

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Turn
