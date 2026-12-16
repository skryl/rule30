import Rule30.WatchHeadCanalTwinGateResult
import Rule30.WatchHeadCanalMeterThirteenLinkRoute

/-! Two independent pins and a complemented copy. One constant upper word
delivers both dates to a second station. The inserted bits stop at +540. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Line
open Packet Plan.Packed
open Meter.Thirteen
open Two (Data)
set_option Elab.async false

def tail := 0x682d119033fc8a
def ports (p : Data) := result p.1 p.2 (!p.1)
def full (p : Data) := join 1 199 (assembled p.1 p.2 (!p.1)) tail
def board (p : Data) (e : Row) :=
  seed p.1 p.2 (!p.1) (fun i => if i≤540 then tail.testBit (i-36).toNat else e i)
def Ordered (x : Row) (p : Data) :=
  Wired x p.1 p.2 (!p.1) ∧ Has x 36 505 tail

def preparedWord (p : Data) := (Cascade.scan 4 (full p) 17).getD 0
def ready (p : Data) := preparedWord p >>> 123

theorem mounted (p : Data) (e : Row) : Ordered (board p e) p := by
  refine ⟨prepared _ _ _ _,?_⟩
  intro i l
  rw [board,seed,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
    show ((36:Int)+↑i-36).toNat=i by omega]

theorem prefix_ok (p : Data) : Cascade.scan 4 (full p) 17=some (preparedWord p) := by
  rcases p with ⟨u,v⟩;cases u <;> cases v <;> decide +kernel

variable {p : Data} {x : Row}

theorem Ordered.boot (h : Ordered x p) :
    trace x (-164) 4 17 ∧ Has (run x 17) (-163) 687 (preparedWord p) :=
  Cascade.scanned h.1.1 (h.1.packed.append h.2) (prefix_ok p)

theorem Ordered.handoff (h : Ordered x p) :
    Lower (run x 17) (-41) 5 ∧ Has (run x 17) (-40) 564 (ready p) := by
  refine ⟨h.1.start.1.west,?_⟩
  intro i l
  rw [ready,Nat.testBit_shiftRight,show (-40:Int)+↑i= -163+↑(123+i:Nat) by omega]
  exact h.boot.2 _ (by omega)

inductive Probe where
  | gate | west | early | late
  deriving DecidableEq,Repr

abbrev Mode := Option Probe

def delay : Mode → Nat
  | none => 0
  | some .gate => 70
  | some .west => 112
  | some .early => 369
  | some .late => 382

def offset : Mode → Nat
  | none => 0
  | some .gate => 47
  | some .west => 18
  | _ => 19

def tick (a : Mode) := 17+delay a
def site (a : Mode) : Int := -40+↑(offset a)
def label (p : Data) (q : Probe) :=
  (ports p).2 && (q != Probe.early || !(ports p).1)

def release (p : Data) : Mode → Nat
  | none => 448+13*(ports p).1.toNat
  | some .gate => 227
  | some .west => 188
  | some .early => 448
  | some .late => 461

def sends (p : Data) (a : Mode) := (ports p).2 ^^ a.isSome
def boundary (p : Data) (a : Mode) := if sends p a then release p a else 548

theorem limits (p : Data) (a : Mode) :
    offset a+delay a<564 ∧ delay a≤release p a ∧ release p a≤548 ∧
    0<release p a ∧ release p a%13=6 := by
  rcases p with ⟨u,v⟩
  cases a with
  | none => cases u <;> cases v <;> decide +kernel
  | some q => cases u <;> cases v <;> cases q <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Line
