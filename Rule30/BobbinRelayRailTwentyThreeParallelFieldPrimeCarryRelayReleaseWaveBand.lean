import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayReleaseClock

/-!
The entire recurring receiver is a 656-Initial.ray band. A block of
periodic stock can be advanced exactly by a finite prefix law,
with the outgoing history matching the incoming history.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Release
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x a s : Tape} {n i j k l m r t : Nat} {b d u : Bool}

namespace Wave

def launchWord : Nat := 0xf42c062e7921c0515970234a089529dbe10642148862a147a0a40a5cf3a5ee9cdcc5697b15aa49b03d785c3bcc16e4eadde3a8622dff5b0eb49aae367683875ece78f9dea7ef2bcfbcc75d4dc56705bd1372
def readWord : Nat := 0x990f2cb0cec73f14bc3352f5007669b7cfebb1b3f82d7ddab5ca27c06f7ade0757ae97d6fd6cd396a65cd10ec5b23b156da3f4a9ecf990fc66e58ca7960778c92a3e62e15882845f9f2c8e7209ca57253590
def nextWord : Nat := 0xe52b929ac84c87965867639f8a5e19a97a803b34dbe7f5d8d9fc16beed5ae513e037bd6f03abd74beb7eb669cb532e688762d91d8ab6d1fa54f67cc87e3372c653cb03bc64951f3170ac41422fcf96473904
def rowWord : Nat := 0x372c653cb03bc64951f3170ac41422fcf96473904e52b929ac84c87965867639f8a5e19a97a803b34dbe7f5d8d9fc16beed5ae513e037bd6f03abd74beb7eb669cb532e688762d91d8ab6d1fa54f67cc87e3

def tiles (w i : Nat) := w.testBit (i%656)
def supply := tiles launchWord
def band := tiles readWord
def lead := digits "202121221212212122120202122"

theorem period (w j : Nat) : tiles w (j+656)=tiles w j := by
  rw [tiles,tiles,show (j+656)%656=j%656 by omega]

private theorem copy (w : Nat) : tiles w=Rec.concat w.testBit 656 (tiles w) := by
  funext i
  rw [Rec.concat]
  split
  · rw [tiles,Nat.mod_eq_of_lt (by omega : i<656)]
  rw [←period w (i-656),Nat.sub_add_cancel (by omega)]

private theorem invert {a b : Nat} {u : Trace}
    (w : walk u b.testBit 656=u)
    (h : Repeat.manyBits u a%2^656=b%2^656) (i : Nat) :
    Repeat.unscan u (tiles b) i=tiles a i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    conv => lhs; rw [copy,Race.Guard.Stable.unpack w]
    rw [Rec.concat]
    split
    · rename_i l
      have eq (j : Nat) (g : j<656) :
          b.testBit j=fillTrace u a.testBit j := by
        have y := congrArg (fun m : Nat => m.testBit j) h
        simpa only [Repeat.many_ok,Nat.testBit_mod_two_pow,g,decide_true,Bool.true_and,
          Bool.and_true] using y.symm
      have q := Zero.Cycle.undo eq u i l
      rw [Repeat.unpacked] at q
      rw [q,tiles,Nat.mod_eq_of_lt l]
    rw [ih _ (by omega),←period a (i-656),Nat.sub_add_cancel (by omega)]

theorem turn {a b : Nat} {u : Trace}
    (w : walk u b.testBit 656=u)
    (h : Repeat.manyBits u a%2^656=b%2^656) :
    fillTrace u (tiles a)=tiles b := by
  rw [←show Repeat.unscan u (tiles b)=tiles a from funext (invert w h),Repeat.packed]

theorem shift : drop band 41=tiles nextWord := by
  have g : ∀j : Fin 656,band (41+j.val)=tiles nextWord j.val := by decide +kernel
  funext i
  have d : (41+i)%656=(41+i%656)%656 := by omega
  rw [drop,band,tiles,d]
  exact (g ⟨i%656,by omega⟩).trans (by rw [tiles,tiles,Nat.mod_mod])

end Wave
end Field.Pair.Prime.SixPulse.Command.Release

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
