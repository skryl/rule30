import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayMotionInput

/-!
The finite input ends at the last signed instruction. Beyond it, every
record is the same growth instruction with a low data pin. The other
exterior is zero. The entire row is an unsigned literal projection.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Motion.Input
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic.Store
open Rule30.Complexity
open Positive (Plan Pin)

variable {α : Type}

def wallpaper (k : Nat) := fixed grow (k%5850)

theorem budget (u : Tally.Program α) (p : Plan α) (w : Program α) :
    left u p w≤16768+704780*Tally.work u+5786*p.length+5850*w.length ∧
    Flag.origin u p≤10918+457200*Tally.work u+3720*p.length := by
  obtain ⟨r,e⟩ := Flag.budget u p []
  exact ⟨Nat.add_le_add_right r _,e⟩

theorem east (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α)
    (z : Int) (h : 0<z) : board a u p w z=false := RingScan.blank _ _ h

theorem periodic (k : Nat) : wallpaper (5850+k)=wallpaper k := by
  rw [wallpaper,wallpaper,show (5850+k)%5850=k%5850 by omega]

theorem early (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α)
    (i : Nat) (h : i<Flag.wall u p) :
    board a u p w (-↑i)=Flag.board a u p [] (-↑i) := by
  rw [Flag.negative,board,RingScan.row,if_neg (by omega),Int.neg_neg,show (i:Int).toNat=i by omega]
  exact Machine.Fixed.tickSame (agrees a u p w) 2 i h

theorem literal (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α)
    (j : Nat) (h : j<p.length) :
    board a u p w (-↑(Flag.Stem.width (Flag.magnify u)+(578*j+21):Nat))=
      Positive.load a (Start.lookup p j) := by
  rw [early _ _ _ _ _ (by unfold Flag.wall Flag.boundary;omega),Flag.literal _ _ _ _ _ h]

theorem physical (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α)
    (j i : Nat) (h : i<5850) :
    board a u p w (-↑(Flag.wall u p+(5850*j+i):Nat))=
      if i=1323 then data a w j else fixed (code w j) i := by
  rw [board,RingScan.row,if_neg (by omega),Int.neg_neg,
    show (↑(Flag.wall u p+(5850*j+i):Nat):Int).toNat=Flag.wall u p+(5850*j+i) by omega]
  exact (congrFun (tail a u p w) (5850*j+i)).trans (atRecord _ _ _ _ h)

theorem input (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α) (j : Nat) :
    board a u p w (-↑(Flag.wall u p+(5850*j+1323):Nat))=Positive.load a (slot w j).2 := by
  rw [physical _ _ _ _ _ _ (by decide),if_pos rfl]
  rfl

theorem outside (w : Program α) (j : Nat) (h : w.length≤j) : slot w j=(grow,Pin.z) := by
  rw [slot,List.getElem?_eq_none h]
  rfl

theorem westSide (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α)
    (k : Nat) : board a u p w (-↑(left u p w+k:Nat))=wallpaper k := by
  rw [left,show Flag.wall u p+5850*w.length+k=
      Flag.wall u p+(5850*(w.length+k/5850)+k%5850) by omega,
    physical _ _ _ _ _ _ (by omega),code,data,outside _ _ (by omega),wallpaper]
  split
  · have e := single grow false Switch.zero (k%5850) (by omega)
    rw [if_pos (by assumption)] at e
    exact e.symm
  rfl

theorem wire (u : Tally.Program α) (p : Plan α) (w : Program α) (z : Int) :
    ∃b : Pin α,∀a,board a u p w z=Positive.load a b := by
  by_cases e : 0<z
  · exact ⟨.z,fun a => east a u p w z e⟩
  obtain ⟨i,rfl⟩ : ∃i : Nat,z= -↑i := ⟨(-z).toNat,by omega⟩
  by_cases h : i<Flag.wall u p
  · obtain ⟨q,r⟩ := Flag.wire u p [] (-↑i)
    exact ⟨q,fun a => (early a u p w i h).trans (r a)⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  rw [show k=5850*(k/5850)+k%5850 by omega]
  by_cases g : k%5850=1323
  · exact ⟨(slot w (k/5850)).2,fun a => by
      rw [physical _ _ _ _ _ _ (by omega),if_pos g];rfl⟩
  obtain ⟨b,d⟩ := Flag.constant (α:=α) (fixed (code w (k/5850)) (k%5850))
  exact ⟨b,fun a => by rw [physical _ _ _ _ _ _ (by omega),if_neg g];exact d a⟩

theorem projection (u : Tally.Program α) (p : Plan α) (w : Program α) :
    ∃v : Int → Pin α,∀a z,board a u p w z=Positive.load a (v z) :=
  ⟨fun z => Classical.choose (wire u p w z),
    fun a z => Classical.choose_spec (wire u p w z) a⟩

end Field.Pair.Prime.SixPulse.Command.Motion.Input
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
