import Rule30.BobbinRelayRailTwentyThreeParallelFieldZero
import Rule30.BobbinRelayRailTwentyThreeParallelFieldRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
An independently encoded instruction stream. The operation, left
operand, and right operand of each stage use disjoint sectors of
the initial row. No sum, carry or count enters the encoder.
-/

namespace Field.Meter
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

abbrev Program := Nat → Mode

def supply (a b : Bits) (f : Program) (j : Nat) : Tape := fun i =>
  prefixTape (command (a (j+i/800)) (b (j+i/800)) (f (j+i/800))) empty (i%800)

variable (a b : Bits) (f : Program)

theorem unpack (j : Nat) :
    supply a b f j=prefixTape (command (a j) (b j) (f j)) (supply a b f (j+1)) := by
  funext i
  by_cases l : i<800
  · rw [supply,Nat.div_eq_of_lt l,Nat.add_zero,Nat.mod_eq_of_lt l]
    exact early _ _ _ _ (by rw [(shape _ _ _).2];exact l)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 800≤i)
  have t := late (command (a j) (b j) (f j)) (supply a b f (j+1)) r
  rw [(shape _ _ _).2] at t
  rw [t,supply,supply,show j+(800+r)/800=j+1+r/800 by omega,
    show (800+r)%800=r%800 by omega]

theorem steady (j : Nat) : Stable (supply a b f j) := by
  unfold Stable
  funext i
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    rw [unpack a b f j,passiveAll]
    by_cases h : i<800
    · exact early _ _ _ _ (by rw [(shape _ _ _).2];exact h)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 800≤i)
    rw [←(shape (a j) (b j) (f j)).2,late,late]
    exact ih _ (by omega) _

variable (c : Bool)

def tape := Rec.concat (Field.head c).testBit 16 (supply a b f 0)

theorem launch :
    Running (tape a b f c) 16 0 c ∧ drop (tape a b f c) 16=supply a b f 0 := by
  have t : Window (tape a b f c) 0 (14+2) (Field.head c).testBit := by
    intro i l
    rw [Nat.zero_add]
    exact if_pos l
  refine ⟨⟨rfl,⟨Live.fits_ok t ?_⟩⟩,Rec.tail _ _ _⟩
  cases c <;> decide +kernel

theorem initial (j i : Nat) (l : i<800) :
    tape a b f c (16+800*j+i)=prefixTape (command (a j) (b j) (f j)) empty i := by
  rw [Nat.add_assoc]
  change drop (tape a b f c) 16 (800*j+i)=_
  rw [(launch _ _ _ _).2,supply,show 0+(800*j+i)/800=j by omega,show (800*j+i)%800=i by omega]

theorem left (j i : Nat) (l : i<240) :
    tape a b f c (16+800*j+i)=prefixTape (first (a j)) empty i := by
  rw [initial _ _ _ _ _ _ (by omega),command,pack,pack]
  exact early _ _ _ _ (by rw [(spans (a j) false).1];omega)

theorem right (j i : Nat) (l : i<268) :
    tape a b f c (16+800*j+(240+i))=prefixTape (second (b j)) empty i := by
  rw [initial _ _ _ _ _ _ (by omega),command,pack,pack,←(spans (a j) false).1,late]
  exact early _ _ _ _ (by rw [(spans false (b j)).2.1];omega)

theorem control (j i : Nat) (l : i<292) :
    tape a b f c (16+800*j+(508+i))=prefixTape (tail (f j)) empty i := by
  rw [initial _ _ _ _ _ _ (by omega),command,pack]
  have k : width (first (a j) ++ second (b j))=508 := by
    rw [count,(spans (a j) false).1,(spans false (b j)).2.1]
  rw [←k,late]

theorem period (m p : Nat)
    (u : ∀j,m≤j → a (j+p)=a j) (v : ∀j,m≤j → b (j+p)=b j)
    (w : ∀j,m≤j → f (j+p)=f j) :
    Repeats (tape a b f c) (16+800*m) (800*p) := by
  intro i l
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 16≤i by omega)
  rw [Nat.add_assoc]
  change drop (tape a b f c) 16 (r+800*p)=drop (tape a b f c) 16 r
  rw [(launch _ _ _ _).2]
  simp only [supply,Nat.zero_add]
  rw [Nat.add_mul_div_left _ _ (by decide : 0<800),Nat.add_mul_mod_self_left,
    u _ (by omega),v _ (by omega),w _ (by omega)]

end Field.Meter

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
