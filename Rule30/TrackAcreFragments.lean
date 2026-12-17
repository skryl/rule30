import Rule30.TrackAcrePeriod

/-! Fixed east flanks for computing the first two command positions.
The first sixteen intervals cross the transient or the right cut.
Every later interval is a slice of the 12,238-site period. -/
namespace Rule30.TrackAcre
open Rule30.Two.Feedback.Five.Dwell (profile)
open Plan.Packed Packet
set_option Elab.async false
set_option maxRecDepth 3500

private def transient : Nat :=
  0xfdcfbef9a64cd8b82a318b72eca61e5e53fb9f732b96985f24ad5316e5e706fb47db7d3786572d3cd24a78589f3c4e0df73e3174923bfd7e79a49edc8fe557f0825e7c62c4e8aa439c3d175db91fdbdd6f9762ff1d89d154efeacbe61c0099b7bad34f7556b2bde919dfd593afb30ef56f52669eeaad48adeafd25ca275f676b5e8e41760f255a915c70877be3fad51ed6bd000000892959c838e10e

private def roof (m : Nat) := join 1 12238 Recurrent.ring Recurrent.ring >>>
  ((-57*(m:Int)+180)%12238).toNat
def fragment (m : Nat) :=
  (if m≤16 then transient >>> (78*(m-1)) else roof m) &&& ones 78

set_option maxHeartbeats 3500000 in
private theorem initial_part (m : Fin 16) (j : Fin 78) :
    (fragment (m.val+1)).testBit j.val=
      if ↑j.val-57*↑(m.val+1:Nat)<(0:Int) then profile (↑j.val-57*↑(m.val+1:Nat))
      else false := by decide +revert +kernel

private theorem wrapped (m j : Nat) (l : 16<m) (u : j<78) :
    (fragment m).testBit j=profile (↑j-57*↑m) := by
  let circle : Row := fun i => Recurrent.ring.testBit (i%12238).toNat
  have a : Has circle 0 12238 Recurrent.ring := by
    intro i hi
    unfold circle
    rw [show ((0:Int)+i)%12238=↑i by omega];simp
  have b : Has circle (0+↑(12238:Nat)) 12238 Recurrent.ring := by
    intro i hi
    unfold circle
    rw [show ((0:Int)+↑(12238:Nat)+i)%12238=↑i by omega];simp
  rw [fragment,if_neg (by omega),Nat.testBit_and,ones_bit,decide_eq_true u,
    Bool.and_true,roof,Nat.testBit_shiftRight,(a.append b) _ (by omega),
    profile,if_pos (by omega),Recurrent.ground,if_pos (by omega)]
  unfold circle
  apply congrArg (Nat.testBit Recurrent.ring)
  apply congrArg Int.toNat
  omega

theorem east_bits (m : Nat) (a : Bool) : Has (vista (m+1) a) 0 78 (fragment (m+1)) := by
  intro j u
  by_cases l : m<16
  · have h := initial_part ⟨m,l⟩ ⟨j,u⟩
    dsimp only at h
    rw [h,Int.zero_add,vista]
    split
    · exact (east_sheet _ _ _ (by unfold cutoff;omega) (by omega)).symm
    rfl
  rw [wrapped _ _ (by omega) u,Int.zero_add,ring _ _ _ (by omega) (by omega)]

end Rule30.TrackAcre
