import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalWire

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The entire recurrent supply is one periodic field of 656 rays.
Advancing one 82-ray visit restores exactly the same infinite tape.
-/

namespace Field.Crystal
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}
def stockWord : Nat := 0xef31d7537159c16f44dcbd0b018b9e487014565c08d282254a76f84190852218a851e82902973ce97ba737315a5ec56a926c0f5e170ef305b93ab778ea188b7fd6c3ad26ab8d9da0e1d7b39e3e77a9fbcaf3
def following : Nat := 0x3875ece78f9dea7ef2bcfbcc75d4dc56705bd1372f42c062e7921c0515970234a089529dbe10642148862a147a0a40a5cf3a5ee9cdcc5697b15aa49b03d785c3bcc16e4eadde3a8622dff5b0eb49aae36768

def stock (j : Nat) := stockWord.testBit (j%656)

theorem periodic (i : Nat) : stock (i+656)=stock i := by
  rw [stock,stock,show (i+656)%656=i%656 by omega]

theorem copy : stock=Rec.concat stockWord.testBit 656 stock := by
  funext i
  rw [Rec.concat]
  split
  · rw [stock,Nat.mod_eq_of_lt (by omega : i<656)]
  · rw [←periodic (i-656),Nat.sub_add_cancel (by omega)]

private theorem rotated : walk prefix54.reverse stockWord.testBit 656=prefix54.reverse := by
  decide +kernel

private theorem consumed : Repeat.manyBits prefix54.reverse following % 2^656=stockWord % 2^656 := by
  decide +kernel

private theorem bitmatch (i : Fin 656) :
    following.testBit i.val=stockWord.testBit ((i.val+82)%656) := by
  revert i
  decide +kernel

private theorem backward (i : Nat) :
    Repeat.unscan prefix54.reverse stock i=stock (i+82) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    conv => lhs;rw [copy,Race.Guard.Stable.unpack rotated]
    rw [Rec.concat]
    split
    · rename_i l
      have eq (r : Nat) (h : r<656) :
          stockWord.testBit r=fillTrace prefix54.reverse following.testBit r := by
        have f := congrArg (fun m : Nat => m.testBit r) consumed
        simpa only [Repeat.many_ok,Nat.testBit_mod_two_pow,h,decide_true,Bool.true_and,
          Bool.and_true] using f.symm
      have g := Zero.Cycle.undo eq prefix54.reverse i l
      rw [Repeat.unpacked] at g
      exact g.trans (bitmatch ⟨i,l⟩)
    · rw [ih _ (by omega),←periodic (i-656+82),show i-656+82+656=i+82 by omega]

theorem loaded : stock=wire stock := by
  have base : ∀i : Fin 82,stock i.val=cell.testBit i.val := by decide +kernel
  funext i
  rw [wire,plate,Rec.concat]
  split
  · exact base ⟨i,by assumption⟩
  · rw [backward,Nat.sub_add_cancel (by omega)]

variable {b : Bool}

theorem repeatCell (hn : 2≤n) (h : live x n i b) (d : drop x n=stock) (k : Nat) :
    live (steps x (54*k)) (n+82*k) i b ∧ drop (steps x (54*k)) (n+82*k)=stock := by
  induction k with
  | zero => exact ⟨h,d⟩
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,steps_add,←Nat.add_assoc n]
    exact send (by omega) ih.1 (ih.2.trans loaded)

theorem perpetual (hn : 2≤n) (h : source x n i b) (d : drop x n=load stock) (k : Nat) :
    live (steps x (444+54*k)) (n+717+82*k) i b ∧
    drop (steps x (444+54*k)) (n+717+82*k)=stock := by
  obtain ⟨p,q⟩ := launch hn h d
  rw [steps_add]
  exact repeatCell (by omega) p q k

end Field.Crystal

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
