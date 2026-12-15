import Rule30.CompassBellCrestSelectorNextData

namespace Rule30.HiddenTile.Selector.Next
open Ruler (frame)

theorem high : ∀a b c d s, word a b c d s >>> 2=upper a b s := by decide +kernel
theorem low : ∀a b s,(upper a b s ^^^ 4)<2^47 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
theorem switched : ∀a b s,tips.all
    (fun u => check 1 (action a b (!s)).toNat 9 66 (2^47*u+(upper a b s ^^^ 4)))=true :=
  by decide +kernel

theorem Contact.select {x : Row} {j : Int} {a b c d s : Bool} (h : Contact x j a b c d s) :
    run (toggle x (j+4)) 43 (j+45)=action a b (!s) := by
  obtain ⟨f,i,l,v⟩ := h
  have y : Strip (toggle x (j+4)) (j+49-↑(47:Nat)) 47 (upper a b s ^^^ 4) := by
    intro k hk
    rw [show j+49-↑(47:Nat)+↑k=j+↑(2+k:Nat) by omega,toggle,f _ (by omega),
      Nat.testBit_xor,←high a b c d s,Nat.testBit_shiftRight,show (4:Nat)=2^2 by decide,
      Nat.testBit_two_pow]
    split
    · rw [decide_eq_true (by omega),Bool.xor_true]
    rw [decide_eq_false (by omega),Bool.xor_false]
  have w : Strip (toggle x (j+4)) (j+49) (Pace.seam.width i) (Pace.seam.value i) := by
    intro k hk
    rw [toggle,if_neg (by omega)]
    exact v _ hk
  obtain ⟨m,g⟩ := possible ⟨i,l⟩
  have p := Pace.join y (w.trim m rfl) (low a b s)
  have r := sound p (List.all_eq_true.mp (switched a b s) _ g) 0 (by decide)
  rw [frame,show j+49-↑(47:Nat)+↑(0:Nat)+↑(43:Nat)=j+45 by omega] at r
  refine r.trans ?_
  cases action a b (!s) <;> rfl

end Rule30.HiddenTile.Selector.Next
