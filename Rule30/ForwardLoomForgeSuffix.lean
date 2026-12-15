import Rule30.ForwardLoomForgeMarker
import Rule30.ForwardLoomForgePins
import Rule30.Front

/-! A direct change to the second digit propagates on the last
affected ray. Check the visible part of the marker when the
perturbation is at most ten cells away. -/
namespace Rule30.ForwardLoom.Forge

private def atIndex (d : Fin 11) : Fin 11 :=
  ⟨if d.val=3 then 10 else if d.val=4 then 7 else
    if d.val=6 then 6 else 10-d.val,by split <;> try omega
                                       split <;> try omega
                                       split <;> omega⟩

private theorem witness : ∀ d : Fin 11,
    let j := atIndex d
    let v := (clock 6 (67-d.val)).testBit (177+(j.val+d.val-10))
    10≤j.val+d.val ∧ (if j.val+d.val=10 then !v else v)≠alarm.pattern.get j := by
  decide +kernel

theorem nearMiss {s : Line} {k : Nat} (h : s (↑k-0)=6)
    (d : Nat) (l : d≤10) {x : Row}
    (e : Rightmost x (run (row s) (period*k+(67-d))) (-↑d)) :
    ¬alarm.fires x := by
  let j := atIndex ⟨d,by omega⟩
  have q := witness ⟨d,by omega⟩
  change 10≤j.val+d ∧
    (if j.val+d=10 then !(clock 6 (67-d)).testBit (177+(j.val+d-10))
     else (clock 6 (67-d)).testBit (177+(j.val+d-10)))≠alarm.pattern.get j at q
  obtain ⟨u,v⟩ := q
  have r := site s k 0 (67-d) (-10+↑j.val) (177+(j.val+d-10))
    (by omega) (by omega)
  rw [h,show port 0+(-10+↑j.val)= -10+↑j.val by unfold port;omega] at r
  intro f
  have a : x (-10+↑j.val)=alarm.pattern.get j := f j
  apply v
  rw [←r,←a]
  split
  · rw [show -10+↑j.val= -(d:Int) by omega]
    exact (Bool.eq_not_of_ne e.1).symm
  exact (e.2 _ (by omega)).symm

end Rule30.ForwardLoom.Forge
