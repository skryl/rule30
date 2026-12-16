import Rule30.WatchHeadCanalTwinGateTape
import Rule30.WatchHeadCanalCascade
import Rule30.CyclicScanTwinDirect

/-! A single Trio instruction computes XOR and AND. The two physical
outputs at 26 and 22 survive in the panel beside the clock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate
open Packet Plan.Packed
open ForwardLoom.Braid.Trio (stored)
open Meter.Thirteen.Two (Data)
open Rule30.CyclicScan
set_option Elab.async false

def brass := 0x42f133034dac51ea5287fb42c34a13d00b55ee18707397b
def assembled (u v w : Bool) := join 1 188 brass (stored u v w)
def result (u v w : Bool) : Data := (u ^^ v, !(v && w))
def Wired (x : Row) (u v w : Bool) :=
  Lower x (-164) 4 ∧ Has x (-163) 188 brass ∧ Has x 25 11 (stored u v w)
def seed (u v w : Bool) (e : Row) : Row := fun i =>
  if i≤ -164 then ground 4 (-164-i).toNat
  else if i≤24 then brass.testBit (i+163).toNat
  else if i≤35 then (stored u v w).testBit (i-25).toNat
  else e i

theorem prepared (u v w : Bool) (e : Row) : Wired (seed u v w e) u v w := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [seed,if_pos (by omega),show ((-164:Int)-(-164-↑i)).toNat=i by omega]
  · intro i l
    rw [seed,if_neg (by omega),if_pos (by omega),show ((-163:Int)+↑i+163).toNat=i by omega]
  intro i l
  rw [seed,if_neg (by omega),if_neg (by omega),if_pos (by omega),
    show ((25:Int)+↑i-25).toNat=i by omega]

def post (u v w : Bool) := (Cascade.scan 4 (assembled u v w) 17).getD 0
def wall := 0x1107c4e4c4e784379fb79c67287048735cf64c7e4ea38

theorem fixed (u v w : Bool) :
    Cascade.scan 4 (assembled u v w) 17=some (post u v w) ∧
    agree 179 (post u v w) wall=true := by
  cases u <;> cases v <;> cases w <;> decide +kernel

theorem panel (p : Data) :
    join 1 15 0x1107 (stored p.1 (!p.2) true)=code p := by
  rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide +kernel

variable {x : Row} {u v w : Bool}

theorem Wired.packed (h : Wired x u v w) : Has x (-163) 199 (assembled u v w) :=
  h.2.1.append h.2.2

theorem Wired.west (h : Wired x u v w) :
    Lower (run x 17) 0 4 ∧ Has (run x 17) 1 15 0x1107 := by
  have g := Cascade.scanned (m:=179) h.1
    (z:=assembled u v w) (fun i l => h.packed i (by omega)) (fixed u v w).1
  have s := g.2.replace (by decide) (fixed u v w).2
  have p : ∀i : Fin 164,wall.testBit (163-i.val)=ground 4 i.val := by
    decide +kernel
  have q : ∀i : Fin 15,wall.testBit (164+i.val)=(0x1107:Nat).testBit i.val := by
    decide +kernel
  constructor
  · intro i
    by_cases l : i<164
    · rw [show (0:Int)-↑i= -164+1+↑(163-i:Nat) by omega,←s _ (by omega)]
      exact p ⟨_,l⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
    rw [show (0:Int)-↑(164+n:Nat)= -164-↑n by omega,
        show 164+n=n+41+41+41+41 by omega,ground,skew,skew,skew,skew]
    exact (g.1.2.phase (u:=8) (by decide)) n
  intro i l
  rw [show (1:Int)+↑i= -164+1+↑(164+i:Nat) by omega,←s _ (by omega)]
  exact (q ⟨_,l⟩).symm

theorem Wired.trio (h : Wired x u v w) :
    Has (run x 17) 16 11 (stored (u ^^ v) (v && w) true) := by
  have c : Has x (-1) 26 (Twin.op 2 true).bits := by
    have g : ∀i : Fin 26,(Twin.op 2 true).bits.testBit i.val=brass.testBit (162+i.val) :=
      by decide +kernel
    intro i l
    rw [show (-1:Int)+↑i= -163+↑(162+i:Nat) by omega,←h.2.1 _ (by omega)]
    exact g ⟨_,l⟩
  let f (i : Nat) := x (25+↑(11:Nat)+i)
  have more := h.2.2.append (show Has x (25+↑(11:Nat)) 8 (Plan.Packed.pack f 8) by
    intro i l;simp only [Plan.Packed.pack_bit,l,decide_true,Bool.true_and,f])
  have e : Twin.admits 2 w=true ∧ Twin.upper 2 u v w=(u ^^ v) ∧
      Twin.lower 2 v w=(v && w) := by cases u <;> cases v <;> cases w <;> decide
  have g := Twin.directTest 2 u v w true e.1 ⟨Plan.Packed.pack f 8,Plan.Packed.pack_lt _ _⟩
  rw [e.2.1,e.2.2] at g
  exact ((c.append more).after (m:=11) 17 (by decide)).replace (by decide) g

theorem Wired.start (h : Wired x u v w) :
    Start (run x 17) (result u v w) := by
  refine ⟨h.west.1,?_⟩
  rw [←panel]
  simp only [result,Bool.not_not]
  exact h.west.2.append h.trio

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate
