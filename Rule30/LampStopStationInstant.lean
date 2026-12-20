import Rule30.LampStopStationWindow
import Rule30.QuickStopCadencePlaneCausal

/-!
At each contact of the four-input Cadence Plane board the whole
queue can be read on that row. No future row, clock sample, input,
command count or alarm value is used by this decoder.
-/
namespace Rule30.LampStop.Station.Instant
open Quick Quick.Stop Quick.Stop.Free Quick.Stop.Free.Port
open Quick.Stop.Free.Port.Cadence
open Quick.Stop.Free.Port.Triplet (Word Cfg before)
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

structure Pins where
  x21 : Bool
  x22 : Bool
  x23 : Bool
  x27 : Bool
  x28 : Bool
  x30 : Bool
  x31 : Bool
  x32 : Bool
  x84 : Bool
  x86 : Bool
  x95 : Bool

def observe (x : Row) : Pins :=
  ⟨x 21,x 22,x 23,x 27,x 28,x 30,x 31,x 32,x 84,x 86,x 95⟩

def Pins.halt (y : Pins) := !y.x21 && !y.x22
def Pins.odd (y : Pins) := y.x21 && (y.x22 || y.x23)
def Pins.head (y : Pins) := if y.odd then y.x30 else y.x31 && y.x84
def Pins.write (y : Pins) := y.odd && y.x30
def Pins.wait (y : Pins) := if y.odd then 17 else 27

def pair (extra : Bool) : Word := if extra then [false,true] else []

def Pins.firstOdd (y : Pins) :=
  if y.x30 then !y.x23 || (!y.x22 && !y.x28)
  else (!y.x22 && !y.x31) || (y.x22 && y.x23 && y.x31)

def Pins.tape (y : Pins) : Word :=
  if y.halt then []
  else if y.odd then
    if y.firstOdd then [y.x30,y.x95,y.x31]
    else [y.x30] ++ pair (if y.x30 then y.x27 else y.x23)
  else if y.x21 then [y.x84,!y.x27,y.x86,y.x32]
  else if y.x31 then
    [y.x84,!y.x27 && (!y.x30 || y.x23)] ++ pair ((!y.x27 && y.x30) || y.x23)
  else [false,true] ++ pair y.x27

def reads (y : Pins) (p : Bool) (w : Word) :=
  y.odd=p ∧ y.tape=w ∧ y.halt=decide (w=[])

instance (y : Pins) (p : Bool) (w : Word) : Decidable (reads y p w) := by
  unfold reads;infer_instance

def unpack (z : Nat) : Pins :=
  ⟨z.testBit 20,z.testBit 21,z.testBit 22,z.testBit 26,z.testBit 27,
   z.testBit 29,z.testBit 30,z.testBit 31,z.testBit 83,z.testBit 85,z.testBit 94⟩

variable {x : Row} {z j k w t : Nat} {a b c d : Bool}

theorem upper (v : Upper x w z) (l : 95≤w) : observe x=unpack z := by
  unfold observe unpack
  congr 1
  all_goals first
    | exact v 20 (by omega)
    | exact v 21 (by omega)
    | exact v 22 (by omega)
    | exact v 26 (by omega)
    | exact v 27 (by omega)
    | exact v 29 (by omega)
    | exact v 30 (by omega)
    | exact v 31 (by omega)
    | exact v 83 (by omega)
    | exact v 85 (by omega)
    | exact v 94 (by omega)

theorem trail (h : Primed x) (v : Upper x (w+11*k) z) (e : eligible x k) :
    Upper (run x (11*k)) w (raw z k) := by
  induction k generalizing w with
  | zero => exact v
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    have p : eligible x k := fun i hi => e i (by omega)
    apply (h.visit p).replay
    apply ih _ p
    rw [show w+11+11*k=w+11*(k+1) by omega]
    exact v

theorem pins (h : Primed x) (v : Upper x (103+11*k) z)
    (e : eligible x k) (l : t≤8) :
    observe (run x (11*k+t))=unpack (forward (raw z k) t) := by
  have u : Upper (run (run x (11*k)) t) (103-t) (forward (raw z k) t) := by
    induction t with
    | zero => exact trail h v e
    | succ t ih =>
      have q := ih (by omega)
      rw [show 103-t=103-(t+1)+1 by omega] at q
      have b := q.step
      rw [(h.visit e).clock (by omega)] at b
      exact b
  rw [run_add]
  exact upper u (by omega)

def snapshot (z j : Nat) :=
  unpack (forward (raw z (2*j)) (offset (decide (j%2=1))))

private theorem finite (a b c d : Bool) : ∀ i : Fin 6,
    (i.val=5 → b=true ∨ d=true) →
    reads (snapshot (Plane.bits a b c d) i.val) (decide (i.val%2=1))
      (stateAt [a,b,c,d] i.val).tape := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem active (u : before (Cadence.start [a,b,c,d]) j) (l : 4<j) : b=true ∨ d=true := by
  cases b <;> cases d <;> simp
  exact u 4 l (by cases a <;> cases c <;> rfl)

theorem transient (u : before (Cadence.start [a,b,c,d]) j) (l : j<6) :
    reads (observe (Plane.contact a b c d j)) (decide (j%2=1))
      (stateAt [a,b,c,d] j).tape := by
  have h := Plane.load a b c d
  have w := h.clock (Plane.live u)
  have p : offset (decide (j%2=1))≤8 := by unfold Cadence.offset;split <;> decide
  rw [Plane.contact,atTime,show 22*j=11*(2*j) by omega,pins h.warm
    (east (Plane.bits a b c d) _) w p]
  exact finite a b c d ⟨j,l⟩ (fun e => active u (by dsimp only at e;omega))

end Rule30.LampStop.Station.Instant
