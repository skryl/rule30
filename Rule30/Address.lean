import Rule30.CheckedStrip
import Rule30.Writeback

/-!
Computed addressing. One register determines which of two memory cells
to toggle. A physically distinct register then reads the newly written
cell, with no contribution from the unselected cell. Every round also
updates the address by an arbitrary two-input truth table.
-/
namespace Rule30.Address
open CheckedStrip Pulse Plan.Packed

abbrev Op := Fin 16

structure Code where
  bits : Nat
  period : Nat
  lag : Nat
  polarity : Nat
  accumulator : Nat

def table : Nat → Code
  | 0 => ⟨0x12a0c98dc8, 8192, 7490, 0x87, 0x6af17be0⟩
  | 1 => ⟨0x9d814230, 8192, 3890, 0x52, 0xc0c82129⟩
  | 2 => ⟨0x25a8ca3534, 8192, 1590, 0x19, 0xbfaadacf⟩
  | 3 => ⟨0x9fe816b38, 8192, 1768, 0xe3, 0xdd669328⟩
  | 4 => ⟨0x470554492, 8192, 656, 0x7a, 0x32bb54dd⟩
  | 5 => ⟨0x20fd0ce29, 8192, 2096, 0x6b, 0x9690f5f3⟩
  | 6 => ⟨0x39ba75cc1a, 8192, 3286, 0xf3, 0x8022e341⟩
  | 7 => ⟨0x119950f8fb, 8192, 5428, 0x0a, 0x81fed1ae⟩
  | 8 => ⟨0x4ab1e3c2, 8192, 5228, 0x69, 0x2cbb5bcc⟩
  | 9 => ⟨0x79fb5fdc, 4096, 3368, 0x41, 0x98efea9d⟩
  | 10 => ⟨0x709e7358, 8192, 1740, 0x3b, 0x5cc3de41⟩
  | 11 => ⟨0x7ff97ac, 8192, 6500, 0x46, 0xc45a3ea0⟩
  | 12 => ⟨0x9a0d8, 512, 232, 0x01, 0xfb8ff480⟩
  | 13 => ⟨0x4db3b2d1f, 8192, 3612, 0xb4, 0x51ab8973⟩
  | 14 => ⟨0x1cc09c0e9b, 2048, 1408, 0x2e, 0xbd77d71d⟩
  | 15 => ⟨0x11c17a5506, 8192, 1096, 0x63, 0x50f663c5⟩
  | _ => ⟨0,0,0,0,0⟩

def code (o : Op) := table o.val

structure State where
  a : Bool
  b : Bool
  addr : Bool
  one : Bool
  zero : Bool
  result : Bool
  deriving DecidableEq, Repr

def State.atAddr (s : State) (v : Bool) := if v then s.one else s.zero
def State.pair (s : State) := s.a.toNat + 2*s.b.toNat
def State.triple (s : State) := s.pair + 4*s.addr.toNat
def State.index (s : State) := s.triple + 8*s.one.toNat + 16*s.zero.toNat
def State.lane (s : State) := s.index + 32*s.result.toNat

def decode (i : Nat) : State :=
  ⟨i.testBit 0,i.testBit 1,i.testBit 2,i.testBit 3,i.testBit 4,i.testBit 5⟩

def next (o : Op) (s : State) : Bool := s.addr ^^ o.val.testBit s.pair

def cycle (o : Op) (s : State) : State :=
  ⟨s.a,s.b,next o s,s.one ^^ s.addr,s.zero ^^ !s.addr,
    s.result ^^ (code o).accumulator.testBit s.index⟩

def execute (o : Op) (s : State) : Nat → State
  | 0 => s
  | n+1 => cycle o (execute o s n)

def mask (o : Op) (s : State) := s.result ^^ (code o).polarity.testBit s.triple

def probe (o : Op) (s : State) := mask o s ^^ s.atAddr (next o s)

def layout (o : Op) (s : State) : Nat → Bool
  | 0 => s.result
  | 1 => s.zero
  | 2 => s.one
  | 3 => s.addr
  | 4 => true
  | 5 => s.b
  | 6 => s.a
  | i+7 => (code o).bits.testBit i

def loaded (x : Row) (o : Op) (s : State) := Ready x 45 (layout o s)

def seed (o : Op) (s : State) : Row := fun j =>
  decide (0 ≤ j ∧ j < 45) && layout o s j.toNat

theorem initial (o : Op) (s : State) : loaded (seed o s) o s := by
  intro i
  simp [seed,show (↑i:Int) < 45 ↔ i < 45 by omega]

def inputs (o : Op) : Samples := fun i => layout o (decode i)
def outputs (o : Op) : Samples := fun i => layout o (cycle o (decode i))

def test (o : Op) : Bool :=
  let v := snapshot 64 (inputs o) 45
  let mid := evolve 64 v (code o).lag
  let after := evolve 64 mid ((code o).period-(code o).lag)
  (after == snapshot 64 (outputs o) 45) &&
    ((mid &&& ones 64) == pack (fun i => probe o (decode i)) 64)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem check0 : ∀ k : Fin 4, test ⟨0+k.val,by omega⟩ = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem check1 : ∀ k : Fin 4, test ⟨4+k.val,by omega⟩ = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem check2 : ∀ k : Fin 4, test ⟨8+k.val,by omega⟩ = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem check3 : ∀ k : Fin 4, test ⟨12+k.val,by omega⟩ = true := by decide +kernel

private theorem checks (o : Op) : test o = true := by
  by_cases h : o.val < 4
  · simpa using check0 ⟨o.val,h⟩
  by_cases h' : o.val < 8
  · have eq := check1 ⟨o.val-4,by omega⟩
    simpa [show 4 + (o.val-4)=o.val by omega] using eq
  by_cases h'' : o.val < 12
  · have eq := check2 ⟨o.val-8,by omega⟩
    simpa [show 8 + (o.val-8)=o.val by omega] using eq
  have eq := check3 ⟨o.val-12,by omega⟩
  simpa [show 12 + (o.val-12)=o.val by omega] using eq

theorem valid : ∀ o : Op, 0 < (code o).lag ∧ (code o).lag < (code o).period ∧
    (code o).period ≤ 8192 ∧ (code o).bits < 2^38 := by decide +kernel

private theorem sum (r t u : Nat) :
    evolve 64 r (t+u) = evolve 64 (evolve 64 r t) u := by
  induction t generalizing r with
  | zero => simp [evolve]
  | succ t ih => rw [Nat.succ_add,evolve,evolve,ih]

theorem verified (o : Op) :
    evolve 64 (snapshot 64 (inputs o) 45) (code o).period = snapshot 64 (outputs o) 45 ∧
    (evolve 64 (snapshot 64 (inputs o) 45) (code o).lag &&& ones 64) =
      pack (fun i => probe o (decode i)) 64 := by
  have h := checks o
  simp only [test,Bool.and_eq_true,beq_iff_eq,← sum,
    Nat.add_sub_of_le (Nat.le_of_lt (valid o).2.1)] at h
  exact h

end Rule30.Address
