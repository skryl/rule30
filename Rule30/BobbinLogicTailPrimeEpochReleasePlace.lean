import Rule30.BobbinLogicTailPrimeEpochReleaseCarrier

/-!
Move the contact to any chosen coordinate in the left-moving frame.
A prescribed western half-line through the preceding site stays
exactly intact. One physical cell at the contact toggles by the
formula result.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Indexed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open SixPulse Command Release
open Rule30.Pulse.Five (Formula)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

namespace West
open Rule30.Complexity
variable {α : Type}

def place (r : Formula α) (j : Int) (z : Row) (v : α → Bool) :=
  Transit.West.shift (row r (Transit.West.shift z (j-8)) v) (8-j)

theorem contactAt (r : Formula α) (j : Int) (z : Row) (v : α → Bool)
    (i : Int) (l : i≤j) :
    Carrier.ray (place r j z v) (start r) i=if i=j then z i ^^ r.eval v else z i := by
  rw [place,Transit.West.shift_ray,Transit.West.shift,
    reach _ _ _ _ (by omega),marked,Transit.West.shift,
    show i+(8-j)+(j-8)=i by omega]
  split <;> split <;> first | rfl | omega

theorem side (r : Formula α) (j : Int) (z : Row) (v : α → Bool) :
    Carrier.Agree (j-1) (Carrier.ray (place r j z v) (start r)) z ∧
    Carrier.ray (place r j z v) (start r) j=(z j ^^ r.eval v) := by
  refine ⟨?_,by rw [contactAt _ _ _ _ _ (by omega),if_pos rfl]⟩
  intro i l
  rw [contactAt _ _ _ _ i (by omega),if_neg (by omega)]

theorem anchored (r : Formula α) {j : Int} {z : Row} (v : α → Bool)
    (h : 0<j) (l : Carrier.Agree 0 z Carrier.background) :
    Commands.Tail (place r j z v) (start r) 0 := by
  rw [←Nat.zero_add (start r)]
  apply back
  intro i _
  rw [contactAt _ _ _ _ _ (by omega),if_neg (by omega),l _ (by omega),
    Commands.edge,Nat.zero_add,phase]

theorem far (r : Formula α) (j : Int) (z : Row) (v : α → Bool)
    (i : Int) (l : j-8-delta r<i) : place r j z v i=false :=
  east _ _ _ _ (by omega)

theorem wires (r : Formula α) (j : Int) (z : Row) (i : Int) :
    ∃p : Positive.Pin α,∀v,place r j z v i=Positive.load v p := by
  rcases projection r (fun _ => Transit.West.shift z (j-8)) (i+(8-j)) with ⟨p,h⟩|⟨f,h⟩
  · exact ⟨p,fun v => h v false⟩
  cases t : f false
  · exact ⟨.z,fun v => (h v false).trans t⟩
  exact ⟨.o,fun v => (h v false).trans t⟩

end West

end Field.Pair.Prime.Epoch.Half.Memory.Indexed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
