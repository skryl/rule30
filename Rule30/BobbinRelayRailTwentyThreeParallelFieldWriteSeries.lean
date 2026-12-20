import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteGateBranch

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
An arbitrary sequence of pending bits. Each enabled instruction
adds the complement of the carry to a common delay. Disabled
instructions preserve it. Time zero already contains the entire
sequence, and eight ticks later every choice occupies one site.
-/

namespace Field.Write.Series
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}

def rules (a : Bits) (j : Nat) : Tape := fun i =>
  slot (a (j+i/152)) empty (i%152)

def board (a : Bits) (c : Bool) := Rec.concat (Field.head c).testBit 16 (rules a 0)
def port (j : Nat) := 16+152*j
def count (a : Bits) (c : Bool) : Nat → Nat
  | 0 => 0
  | j+1 => count a c j+(plus (a j) c).toNat

theorem early (d : Bool) (s t : Tape) (j : Nat) (l : j<152) :
    slot d s j=slot d t j := by
  rw [slot,slot,load,load,Rec.concat,Rec.concat]
  split
  · rfl
  exact Field.early _ _ _ _ (by rw [show width suffix=118 by rfl];omega)

theorem blocks (d : Bool) (s : Tape) : drop (slot d s) 152=s := by
  rw [show 152=34+width suffix by rfl,Rec.split,slot,load,Rec.tail,Machine.Finite.later]

variable (a : Bits)

theorem expose (j : Nat) : rules a j=slot (a j) (rules a (j+1)) := by
  funext i
  by_cases l : i<152
  · rw [rules,Nat.div_eq_of_lt l,Nat.add_zero,Nat.mod_eq_of_lt l]
    exact early _ _ _ _ l
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 152≤i)
  have t := congrFun (blocks (a j) (rules a (j+1))) r
  rw [drop] at t
  rw [t,rules,rules,show j+(152+r)/152=j+1+r/152 by omega,show (152+r)%152=r%152 by omega]

theorem stable (j : Nat) : Stable (rules a j) := by
  unfold Stable
  funext i
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    rw [expose a j,slot,passive,passiveAll]
    by_cases l : i<152
    · exact early _ _ _ _ l
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 152≤i)
    change drop (slot (a j) _) 152 r=drop (slot (a j) _) 152 r
    rw [blocks,blocks]
    exact ih r (by omega) _

variable (c : Bool)

theorem boot : Running (board a c) 16 0 c ∧ drop (board a c) 16=rules a 0 := by
  have t : Window (board a c) 0 (14+2) (Field.head c).testBit := by
    intro i l
    rw [Nat.zero_add]
    exact if_pos l
  refine ⟨⟨rfl,⟨Live.fits_ok t ?_⟩⟩,Rec.tail _ _ _⟩
  cases c <;> decide +kernel

theorem literal (j : Nat) : drop (board a c) (port j)=slot (a j) (rules a (j+1)) := by
  rw [port,Rec.split,(boot a c).2,←expose]
  funext i
  rw [drop,rules,rules,show 0+(152*j+i)/152=j+i/152 by omega,
    show (152*j+i)%152=i%152 by omega]

theorem flow (j : Nat) :
    Running (steps (board a c) (96*j)) (port j) (count a c j) c ∧
    drop (steps (board a c) (96*j)) (port j)=rules a j := by
  induction j with
  | zero => exact boot _ _
  | succ j ih =>
    obtain ⟨g,t⟩ := advance (by unfold port;omega) ih.1 (ih.2.trans (expose a j))
    rw [stack,cycle (stable a (j+1))] at t
    rw [show port (j+1)=port j+152 by unfold port;omega,Nat.mul_succ,steps_add,count]
    exact ⟨g,t⟩

end Field.Write.Series

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
