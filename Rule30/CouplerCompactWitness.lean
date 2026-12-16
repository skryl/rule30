import Rule30.CouplerCompactWord

/-! An explicit width-198 cycle with an external bit at each tick. -/
namespace Rule30.Coupler.Wicket.Compact
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)


variable {a : Int} {k m n : Nat} {x y z : Row}

def two : Nat → Nat
  | 0 => 0x66e9b4b03080049a8f0c0af288fab3a5382c4d9d70b7f88a
  | 1 => 0xba2e979859c00fead1961a1edd0a9cbdcc66f4e519900dda
  | 2 => 0x418b62f0ecce60102a5af32b22459ae78476ba173daef8144b
  | 3 => 0x62d936192773b0386bca1de9f7ecea38ce928b31c4a20c36f8
  | 4 => 0x364fd32ff91c984ca87b242e10272b4d72fed9da6fb716520d
  | 5 => 0x13f05de00fa7ecf7ac89fe633879e9751e024e4ba091b3df14
  | 6 => 0x7c18c43010b82710a7de03b5cc8e2f15a307f3f8b1fa9c41b7
  | 7 => 0x62d6e58398c79b9b843049477d361b4b5881c0d9a0ae6e291
  | 8 => 0x4b6523cc4ed68e8e8ce58ff6905d329794dc2614eb1a3a36fa
  | 9 => 0x793df476f252d2d2d73cd012f8c5def0f7467b3729ab4b520a
  | 10 => 0xfc416921fde5e5e51c7583e0d6c4219116b89d1eea9795f1a
  | 11 => 0x106e32ff2043c3c3da694c431526e72fbb28de5a22af0f41aa
  | 12 => 0x78a35e01f0e464644baf76e5b5fa39e089ed43cb76a19162aa
  | 13 => 0xdb54302193ebebef8a1123c940b4e31de25647912b2fb36ab
  | 14 => 0x149565872fc282820db3bf47f619735a437d3e8fbe9e09d2a8
  | 15 => 0x77f53cc9e066c6c7149c8168132f1d4be505c2d082e31e5ead
  | 16 => 0x1015c77e30ba6a69b7e7c32c3de1a5783d8c6659c635a3c2a4
  | 17 => 0x38346903598babae903865e64432bd0c44d6bbce6b54b466bf
  | 18 => 0x4c56af854ed8a8a2f84cbc3bee5e8596ef528873a95796ba81
  | 19 => 0x76d2a0cd724dadb60cf7864823c2ccf2215edc9caf50f28ac2
  | 20 => 0x125eb1751ff4a4931710cbfc7466771f734247e7a1591eda66
  | 21 => 0x7fc29b15a017bffdb1b9780696bb91a11d67e838b34fa24bba
  | _ => 0x66e9b4b03080049a8f0c0af288fab3a5382c4d9d70b7f88a

private theorem table : ∀t : Fin 22,Check two 198 t.val := by decide +kernel

theorem witness (a : Int) : Chart a 198 2 two := by
  refine ⟨by decide,?_,?_,?_,?_,?_⟩
  · have d : ∀t : Fin 23,two t.val<2^199 := by decide +kernel
    exact fun t l => d ⟨t,by omega⟩
  · apply ready (base a two 0)
    rw [packed];decide +kernel
  · intro j l
    rw [read,if_neg (by omega),show (a+3-a).toNat=3 by omega]
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> decide +kernel
  · intro t l
    exact edge (table ⟨t,l⟩) a
  intro j _
  rw [read,read,if_neg (by omega),if_neg (by omega)]
  rfl

theorem replay18 (a : Int) (x : Row) (e : Same a 198 x (read a two 0)) :
    Survives x a 18 := by
  have h := fromChart (witness a)
  refine ⟨transfer (n:=198) (fun i l => (e i l).symm) (by decide) h.start,?_⟩
  intro j l v
  rw [Low,cone h e _ _ (by omega),Nat.mul_mod_mul_left,
    h.high _ (Nat.mod_lt _ h.positive)] at v
  contradiction

end Rule30.Coupler.Wicket.Compact
