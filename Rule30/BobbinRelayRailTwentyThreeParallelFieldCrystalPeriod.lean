import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalEternal
import Rule30.LampStopCrystalClock

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The launch requires just the 717 literal rays and a rotation
of the idle field. Every complete input group of four Q pulses
leaves this entire tape fixed.
-/

namespace Field.Crystal
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}
theorem base : drop (load stock) 717=Repeat.unscan lead.reverse stock := Rec.tail _ _ _

theorem invariant : Repeat.unscan (stack 4) (load stock)=load stock := by
  have p (i : Nat) (l : i<717) : load stock i=entry.testBit i := if_pos l
  funext i
  by_cases l : i<717
  · have eq (j : Nat) (a : j<717) : load stock j=fillTrace (stack 4) entry.testBit j :=
      (p j a).trans (regular.2 ⟨j,a⟩).symm
    have q := Zero.Cycle.undo eq (stack 4) i l
    rw [Repeat.unpacked] at q
    exact q.trans (p _ l).symm
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 717≤i)
  change drop (Repeat.unscan (stack 4) (load stock)) 717 i=drop (load stock) 717 i
  have g : Repeat.unscan layer.reverse (Repeat.unscan lead.reverse stock)=
      Repeat.unscan lead.reverse stock := by
    rw [←Watch.preclock]
    rw [Repeat.unpacked,Watch.preclock]
  rw [Race.Guard.Stable.after,Profile.cover p,regular.1,base,g]

def offsetWord : Nat := 0x88b7fd6c3ad26ab8d9da0e1d7b39e3e77a9fbcaf3ef31d7537159c16f44dcbd0b018b9e487014565c08d282254a76f84190852218a851e82902973ce97ba737315a5ec56a926c0f5e170ef305b93ab778ea1

private theorem crossed :
    walk (layer.take 12).reverse stockWord.testBit 656=(layer.take 12).reverse := by
  decide +kernel

private theorem consumed :
    Repeat.manyBits (layer.take 12).reverse offsetWord % 2^656=stockWord % 2^656 := by
  decide +kernel

private theorem bitmatch (i : Fin 656) :
    offsetWord.testBit i.val=stockWord.testBit ((164+i.val)%656) := by
  revert i
  decide +kernel

private theorem offset (i : Nat) :
    Repeat.unscan (layer.take 12).reverse stock i=stock (164+i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    conv => lhs;rw [copy,Race.Guard.Stable.unpack crossed]
    rw [Rec.concat]
    split
    · rename_i l
      have eq (r : Nat) (h : r<656) :
          stockWord.testBit r=fillTrace (layer.take 12).reverse offsetWord.testBit r := by
        have f := congrArg (fun m : Nat => m.testBit r) consumed
        simpa only [Repeat.many_ok,Nat.testBit_mod_two_pow,h,decide_true,Bool.true_and,
          Bool.and_true] using f.symm
      have g := Zero.Cycle.undo eq (layer.take 12).reverse i l
      rw [Repeat.unpacked] at g
      exact g.trans (bitmatch ⟨i,l⟩)
    · rw [ih _ (by omega),←periodic (164+(i-656)),show 164+(i-656)+656=164+i by omega]

theorem tail : drop (load stock) 717=drop stock 164 := by
  have q (k : Nat) : fillTrace (Twin.train pulse48.reverse [] k) stock=stock := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Twin.train,fill_append,ih,Watch.stable]
  have eq : fillTrace lead.reverse (drop stock 164)=stock := by
    rw [show lead.reverse=Twin.train pulse48.reverse [] 9++(layer.take 12).reverse by rfl,
      fill_append,←show Repeat.unscan (layer.take 12).reverse stock=drop stock 164 from funext offset,
      Repeat.packed,q]
  rw [base]
  exact (congrArg (Repeat.unscan lead.reverse) eq.symm).trans (Repeat.unpacked _ _)

theorem west (j : Nat) : load stock (717+j+656)=load stock (717+j) := by
  rw [Nat.add_assoc]
  change drop (load stock) 717 (j+656)=drop (load stock) 717 j
  rw [tail,drop,drop,←Nat.add_assoc,periodic]

end Field.Crystal

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
