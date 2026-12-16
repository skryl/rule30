import Rule30.CopperGuardPinTest

/-! A low contact excludes any later strip reaching seven cells
west of the nine-cell prefix, for every possible eastern continuation. -/
namespace Rule30.Copper.GuardPin
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000


set_option maxHeartbeats 5000000 in
theorem waiting : ∀j : Fin 7,Excluded 7 (83+39*↑(j.val+1:Nat)) 10
    (Pin.mask false (j.val+1)) := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem locked : ∀j : Fin 11,Excluded 7 (18+39*↑j.val) 9
    (shield j.val) := by decide +kernel

theorem low {x : Row} {s A B : Int} {t : Nat}
    (h : Pin.Port x A) (a : x A=false) (l : 0<t) (u : s≤A-16) :
    ¬Strip (run x t) s B := by
  by_cases r : t<8
  · have f := Pin.follow h a (t:=t) (by simp [Pin.delay];omega)
    have w := waiting ⟨t-1,by omega⟩
    dsimp only at w
    rw [Nat.sub_add_cancel l] at w
    exact exclude f w (by omega)
  have f := (Pin.locked h a).keep (by decide) (t-8)
  rw [←run_add,show 8+(t-8)=t by omega] at f
  exact exclude f (locked ⟨(6+(t-8))%11, by omega⟩) (by omega)

end Rule30.Copper.GuardPin
