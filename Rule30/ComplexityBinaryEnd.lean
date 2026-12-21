import Rule30.ComplexityBinaryLong
import Rule30.ComplexityBinaryHigh
import Rule30.ComplexityBinaryLow

/-!
End-to-end timed statements, including the single-bit arithmetic
that maps a raw cell address to a command address in either order.
-/
namespace Rule30.Complexity.Packed.Binary
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Balanced (Op act exec)
open Balanced.Op
open Actions (Cell)
open Positive (Pin Plan load)
open Rotor.Cap (detector)
set_option maxHeartbeats 4600000
set_option maxRecDepth 9200
set_option Elab.async false
variable {α : Type} {b : Bool} {m : Nat}

namespace Patch.Serial
variable {f : Nat → Bool} {w : List Op}

theorem central (low : Bool) (a : Prints f (bits w)) (e : (bits w).length=2^m)
    (h : Holds w b) :
    Rule30.run (row m (printCell low m f)) (clock (2^m)) (atSite m)=b := by
  rw [orbit low a e,Finger.result_append,label h]
  cases b <;> rfl

theorem circuit (v : Fin m → Bool) (p : High.Net m) (j : Fin m)
    (h : Prints f (bits (Top.tape v p j))) :
    let width := 4*p.length+5
    Rule30.run (row width (printCell false width f)) (clock (2^width)) (atSite width)=
      High.value v p j := by
  exact central false h (Top.count _ _ _)
    (padded (High.correct v p j) (Top.preserve _ _ _))

open Symbolic (Move play)
open Pulse.Five (Formula)

theorem quantified [DecidableEq α] (v : Formula α) (qs : List (Move α)) (k : Nat)
    (l : (Low.sheet v).length≤2^k) (h : Prints f (bits (Bottom.tape v k qs))) :
    let width := 3+(4*qs.length+k)
    Rule30.run (row width (printCell true width f)) (clock (2^width)) (atSite width)=
      play v.eval qs (fun _=>false) := by
  have g : Holds (Low.strip v qs) (play v.eval qs (fun _=>false)) :=
    (Low.sheetGood v).full qs ⟨_,Low.sheetSize v⟩ (fun _=>false)
  exact central true h (Bottom.count _ _ l) (padded g (Bottom.preserve _ _ _ _))

theorem available (v : List Bool) : Prints (fun j=>v[j]?.getD false) v := by
  intro j h
  dsimp only
  rw [List.getElem?_eq_getElem h]
  rfl

end Patch.Serial
end Rule30.Complexity.Packed.Binary
