import Rule30.CouplerStripeSelectBankLatchResult

/-! Three independent pins on a finite row. The two-bit
counter is advanced by two or three according to the third bit.
The auxiliary western cell matters only on the active branch. -/
namespace Rule30.WriteChain.Select.Bank.Vote
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)

def high (p q r : Bool) := p ^^ !(q && r)
def low (q r : Bool) := q ^^ r
def choice (p q r : Bool) := r ^^ (q && p)
def west (z q r : Bool) := z ^^ !(q || r)

def valid (z q r : Bool) := z=true ∨ (q=false ∧ r=false)

def word (z p q r : Bool) : Nat :=
  0xde0d3d30 + z.toNat + 2*p.toNat + 8*q.toNat + 0x200000*r.toNat

def seed (p q r : Bool) : Row := fun i =>
  if 0≤i then (word true p q r).testBit i.toNat else false

def Loaded (x : Row) (z p q r : Bool) :=
  ∀i : Nat,x i=(word z p q r).testBit i

def run (p q r : Bool) : Nat → Bool × Bool
  | 0 => (p,q)
  | k+1 =>
    let v := run p q r k
    (high v.1 v.2 r,low v.2 r)

def number (p q : Bool) := 2*p.toNat+q.toNat

theorem transition (p q r : Bool) :
    number (high p q r) (low q r)=(number p q+2+r.toNat)%4 := by
  decide +revert +kernel

theorem addition (p q r : Bool) (k : Nat) :
    number (run p q r k).1 (run p q r k).2=(number p q+k*(2+r.toNat))%4 := by
  induction k with
  | zero => cases p <;> cases q <;> simp [run,number]
  | succ k ih =>
    rw [run]
    dsimp only
    rw [transition,ih,Nat.succ_mul]
    omega

theorem launch (p q r : Bool) : Loaded (seed p q r) true p q r := by
  intro i
  simp [seed]

theorem safe (z q r : Bool) (v : valid z q r) : valid (west z q r) (low q r) r := by
  unfold valid at *
  decide +revert +kernel

theorem width (z p q r : Bool) : word z p q r<2^32 := by decide +revert +kernel

theorem layout (z p q r : Bool) (i : Fin 32) :
    (word z p q r).testBit i.val=
      (if i.val=0 then z else if i.val=1 then p else if i.val=3 then q else
       if i.val=21 then r else (0xde0d3d30:Nat).testBit i.val) := by
  decide +revert +kernel

theorem literal (p q r : Bool) (i : Int) :
    seed p q r i=(if i=1 then p else if i=3 then q else if i=21 then r else
      if 0≤i ∧ i<32 then (0xde0d3d31:Nat).testBit i.toNat else false) := by
  by_cases a : i<0
  · rw [seed,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega)]
  by_cases l : i<32
  · let k : Fin 32 := ⟨i.toNat,by omega⟩
    have e : ∀b c d : Bool,∀j : Fin 32,(word true b c d).testBit j.val=
        (if j.val=1 then b else if j.val=3 then c else if j.val=21 then d else
          (0xde0d3d31:Nat).testBit j.val) := by decide +kernel
    rw [seed,if_pos (by omega),e p q r k]
    dsimp only [k]
    simp only [show (i.toNat=1)=(i=1) from propext (by omega),
      show (i.toNat=3)=(i=3) from propext (by omega),
      show (i.toNat=21)=(i=21) from propext (by omega),if_pos (by omega : 0≤i ∧ i<32)]
  have e := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width true p q r)
    (Nat.pow_le_pow_right (by decide) (by omega : 32≤i.toNat)))
  rw [seed,if_pos (by omega),e,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega)]

end Rule30.WriteChain.Select.Bank.Vote
