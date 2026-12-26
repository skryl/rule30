import Rule30.SuccinctWestWave
import Rule30.SuccinctWestBarrier

/-! Five explicit waves, including their spatial translates. -/
namespace Rule30.Succinct.West.Wave
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 10000

abbrev Kind := Fin 5

def width (b : Kind) :=
  if b=0 then 1 else if b=1 then 5 else if b=2 then 65 else 67

def data (b : Kind) : Nat :=
  if b=0 then 0 else if b=1 then 7 else if b=2 then 0x10182c66ba8ada4bf
  else if b=3 then Barrier.amber else Barrier.blue

def pattern (b : Kind) (s : Int) : Row :=
  fun i => (data b).testBit (((s+i)%↑(width b)).toNat)

def kind (n : Nat) : Kind :=
  if n=0 then 0 else if n<6 then 1 else if n<71 then 2 else if n<138 then 3 else 4

def member (n : Nat) := pattern (kind n) n

theorem length (b : Kind) : 0<width b ∧ width b≤67 := by decide +revert +kernel

theorem tables : ∀b : Kind,∀k : Fin (width b),
    (evolve (word (pattern b 0) 0 83) 8).testBit k.val=pattern b 0 (↑k.val+9) := by
  decide +kernel

theorem congruent (b : Kind) (s i : Int) (j : Int) :
    pattern b s (i+j)=pattern b 0 ((s+i)%↑(width b)+j) := by
  simp only [pattern,Int.zero_add,←Int.add_assoc,Int.emod_add_emod]

theorem actual (b : Kind) (s : Int) : Drifts (pattern b s) := by
  intro i
  let o := i-8
  let k := (s+o)%↑(width b)
  have l := length b
  have a : 0≤k := Int.emod_nonneg _ (by omega)
  have c : k<↑(width b) := Int.emod_lt_of_pos _ (by omega)
  have tip (j : Nat) (e : j<17) :
      (word (pattern b 0) 0 83 >>> k.toNat).testBit j=pattern b s (o+↑j) := by
    rw [Nat.testBit_shiftRight,takeWord _ _ _ _ (by omega),congruent b s o]
    congr 1
    change _=k+_
    omega
  have q := clock (pattern b s) o _ _ tip 8 0 (by decide)
  have slide (z t i : Nat) :
      (evolve (z >>> k.toNat) t).testBit i=(evolve z t).testBit (k.toNat+i) := by
    induction t generalizing i with
    | zero => simp only [evolve,Nat.testBit_shiftRight]
    | succ t ih =>
      have r (x j : Nat) := update_bit (L:=1) (i:=j) (j:=0) x
      simp only [bit,Nat.one_mul,Nat.add_zero] at r
      rw [evolve,evolve,r,r,ih,ih,ih,Nat.add_assoc,Nat.add_assoc]
  rw [slide,Nat.add_zero,tables b ⟨k.toNat,by omega⟩,
    show o+↑(0:Nat)+↑(8:Nat)=i by unfold o;omega] at q
  rw [←q,show i+1=o+9 by unfold o;omega,congruent b s o]
  change pattern b 0 (↑k.toNat+9)=pattern b 0 (k+9)
  rw [Int.toNat_of_nonneg a]

theorem member_drifts (n : Nat) : Drifts (member n) := actual _ _

end Rule30.Succinct.West.Wave
