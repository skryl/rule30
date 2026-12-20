import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteTallyStock

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The signed value is a displacement against the fixed clock.
Even after a negative crossing the marker continues to carry
the exact integer, including arbitrarily large negative values.
-/

namespace Field.Write.Tally
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d sub : Bool}


variable (m a : Bits) (c : Bool)

def value : Nat → Int
  | 0 => c.toNat
  | j+1 => value j + ↑(!m j && a j).toNat - ↑(m j && a j).toNat

def balance : Nat → Nat
  | 0 => c.toNat
  | j+1 => balance j + 38 + (!m j && a j).toNat - (m j && a j).toNat

def index (j : Nat) := balance m a c j/2
def carryBit (j : Nat) := word (balance m a c j)

theorem exactValue (j : Nat) : (balance m a c j : Int)=38*↑j+value m a c j := by
  induction j with
  | zero => simp [balance,value]
  | succ j ih =>
    rw [balance,value]
    have l : (m j && a j).toNat≤1 := by cases (m j && a j) <;> decide
    omega

theorem limits (j : Nat) : 37*j≤balance m a c j ∧ balance m a c j≤39*j+1 := by
  induction j with
  | zero => cases c <;> simp [balance]
  | succ j ih =>
    rw [balance]
    cases m j <;> cases a j <;> simp <;> omega

theorem arithmeticAt (j : Nat) :
    balance m a c (j+1)=
      2*(index m a c j+(3+gain (m j) (a j) (carryBit m a c j)))+
      (carryBit m a c j ^^ a j).toNat := by
  have e := amount (m j) (a j) (carryBit m a c j)
  have b : balance m a c j=2*index m a c j+(carryBit m a c j).toNat := by
    unfold index carryBit
    cases h : word (balance m a c j) <;> simp [word] at h ⊢ <;> omega
  rw [balance]
  omega

theorem carried (j : Nat) : Running (board m a c) (port j) (index m a c j)
    (carryBit m a c j) := by
  induction j with
  | zero =>
    rw [index,carryBit,balance]
    cases c
    · exact (boot m a false).1
    · exact (boot m a true).1
  | succ j ih =>
    have r := arrive (by unfold port;omega) ih (literal m a c j)
    unfold index carryBit
    rw [arithmeticAt,(encode _ _).1,(encode _ _).2,
      show port (j+1)=port j+336 by unfold port;omega]
    exact r

theorem pending (l : k≤index m a c j) :
    Running (steps (board m a c) (12*k)) (port j) (index m a c j-k) (carryBit m a c j) ∧
    drop (steps (board m a c) (12*k)) (port j)=block (m j) (a j) (rules m a (j+1)) := by
  have h := carried m a c j
  rw [show index m a c j=k+(index m a c j-k) by omega] at h
  exact ⟨h.delay,h.pulses.split.1.stock (literal m a c j) (ready _ _ (stable m a (j+1)))⟩

theorem found (l : k≤index m a c j) :
    Machine.sample (row (board m a c)) (12*k+9) (port j)=(index m a c j==k) := by
  obtain ⟨h,p⟩ := pending m a c l
  have u : steps (board m a c) (12*k) (port j)=false := by
    change drop _ (port j) 0=_
    rw [p]
    rfl
  rw [Machine.ordinary,steps_add,zeroBit h u]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  omega

theorem decoded (j : Nat) :
    let i := index m a c j
    let b := Machine.sample (row (board m a c)) (12*i+6) (port j-1)
    (2*↑i: Int)+↑b.toNat-38*↑j=value m a c j := by
  have h := (carried m a c j).mark
  rw [show port j=port j-1+1 by unfold port;omega] at h
  dsimp only
  rw [Machine.ordinary,steps_add,stored h,carryBit,index]
  have e := exactValue m a c j
  cases p : word (balance m a c j) <;> simp [word] at p ⊢ <;> omega

end Field.Write.Tally

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
