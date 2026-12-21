import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySaturateClamp

/-!
Passive charges increase the count only on the marked branch. A final debit resets the marker.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Saturate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Weight.Range.Twelve (device)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

def pay : List Tile := [3,0,0,1,0,0,0,0]
def idle : List Tile := [4,0,1,0,0,0,0]
def debit : List Tile := [0,0,3,0,0,0,0]

private def gain0 : List Hop := [
  ⟨3,[(14,digits "2212012122012202120122"),(14,digits "121212020200121212020200122020202020")],digits "122212002122"⟩,
  ⟨0,[],digits "200212200020202021212"⟩,
  ⟨1,[],digits "20020201222121220002020"⟩,
  ⟨1,[],digits "200202000122020020202020"⟩,
  ⟨1,[],digits "202121212120200212002122"⟩,
  ⟨1,[],digits "1220212212121220002122"⟩,
  ⟨0,[],digits "200212200020202021220021202021212"⟩,
  ⟨1,[],digits "20020201222"⟩]

private def debit0 : List Hop := [
  ⟨1,[],digits "202121212"⟩,
  ⟨1,[],digits "12202122"⟩,
  ⟨2,[(14,digits "22120121212020202120"),(14,digits "12121202020012121212212121212121212")],digits "20020200122020202000"⟩,
  ⟨1,[],digits "2021212121212121212"⟩,
  ⟨1,[],digits "1220212212121220"⟩,
  ⟨0,[],digits "20021220002020202122002120"⟩,
  ⟨1,[],digits "20020201222"⟩]

private def idle0 : List Hop := [
  ⟨3,[(14,digits "2212012122012202120122"),(14,digits "121212020200121212020200122020202020"),(14,digits "012201221200012201221200012201221200202012201220")],digits "200212200021221200212212"⟩,
  ⟨1,[],digits "20020201220021221212"⟩,
  ⟨1,[],digits "20020200012121220012122"⟩,
  ⟨1,[],digits "2021212122012200121200"⟩,
  ⟨1,[],digits "122021221200212212002"⟩,
  ⟨0,[],digits "20021220002020202122001220122012"⟩,
  ⟨1,[],digits "20020201222"⟩]

private def gain1 : List Hop := [
  ⟨3,[(14,digits "2212012122012212002020202"),(14,digits "12121202020012121202020012120122012")],digits "2001220202"⟩,
  ⟨1,[],digits "200202020"⟩,
  ⟨1,[],digits "2021220"⟩,
  ⟨1,[],digits "2002121212"⟩,
  ⟨1,[],digits "200202020"⟩,
  ⟨1,[],digits "2021220"⟩,
  ⟨1,[],digits "12222"⟩,
  ⟨0,[],digits "200212200020"⟩]

private def debit1 : List Hop := [
  ⟨1,[],digits "20020201222"⟩,
  ⟨1,[],digits "202121212"⟩,
  ⟨3,[(14,digits "221201212201222220212"),(14,digits "12121202020012121202020012122000")],digits "2001212"⟩,
  ⟨1,[],digits "20202"⟩,
  ⟨0,[],digits "200212201220122"⟩,
  ⟨1,[],digits "20021220002020"⟩,
  ⟨1,[],digits "20020201222"⟩]

private def idle1 : List Hop := [
  ⟨4,[(14,digits "2212012122012212002020202"),(14,digits "12121202020012121202020012120122012"),(14,digits "012201221200012201221200012201221200012120002")],digits "122222"⟩,
  ⟨0,[],digits "20021220002020"⟩,
  ⟨1,[],digits "200212200020201222"⟩,
  ⟨1,[],digits "2002020122212122"⟩,
  ⟨1,[],digits "2021212122012"⟩,
  ⟨1,[],digits "122021221200"⟩,
  ⟨0,[],digits "200212200020"⟩]

theorem pay_ok (b : Bool) :
    Trio.Panel (register b) (register b) (tape pay) 152 (8+b.toNat) := by
  cases b
  · exact verify (ts:=pay) (gs:=gain0) (by decide +kernel)
  exact verify (ts:=pay) (gs:=gain1) (by decide +kernel)

theorem idle_ok (b : Bool) :
    Trio.Panel (register b) (register b) (tape idle) 152 8 := by
  cases b
  · exact verify (ts:=idle) (gs:=idle0) (by decide +kernel)
  exact verify (ts:=idle) (gs:=idle1) (by decide +kernel)

theorem debit_ok (b : Bool) :
    Trio.Panel (register b) (register false) (tape debit) 132 (7+b.toNat) := by
  cases b
  · exact verify (ts:=debit) (gs:=debit0) (by decide +kernel)
  exact verify (ts:=debit) (gs:=debit1) (by decide +kernel)

def charges : Nat → List Tile
  | 0 => debit
  | r+1 => pay++charges r

theorem charges_size (r : Nat) : span (charges r)=152*r+132 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [charges,span_append,show span pay=152 by rfl,ih];omega

theorem charge_ok (b : Bool) (r : Nat) :
    Trio.Panel (register b) (register false) (tape (charges r)) (152*r+132)
      (8*r+7+(r+1)*b.toNat) := by
  induction r with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add,Nat.one_mul] using debit_ok b
  | succ r ih =>
    have e : tape (charges (r+1))=fun s => tape pay (tape (charges r) s) :=
      funext (tape_append pay (charges r))
    rw [e,show 152*(r+1)+132=152+(152*r+132) by omega,
      show 8*(r+1)+7+(r+1+1)*b.toNat=8+b.toNat+(8*r+7+(r+1)*b.toNat) by
        cases b <;> simp <;> omega]
    exact (pay_ok b).follow ih

end Field.Pair.Prime.SixPulse.Command.Saturate
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
