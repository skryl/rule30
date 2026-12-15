import Rule30.HiddenTileRegisterApproach

/-! After the output tick, no continuation to the east can
produce a second report. The first eight ticks follow by overlap.
The alternating western region covers the first bit from then on. -/
namespace Rule30.HiddenTile.Register
open Restart (Bits Bar)
open Ruler (frame)

theorem noRepeat : ∀ t : Fin 9, 0<t.val → ¬∀ i : Fin 32,
    (Pace.roll mark t.val).testBit i.val=mark.testBit (i.val+t.val) := by decide +kernel

variable {x y : Row} {k t : Nat} {w : Bits} {b c d : Bool}

theorem after (a : ∀ i : Int, i< -2 → y i=target i) (l : 0<t) :
    ¬detector.fires (run y t) := by
  intro bad
  rw [fires] at bad
  by_cases small : t<9
  · have p : Strip y (-194) 192 mark := by
      intro i hi
      rw [a _ (by omega),target,if_neg (by omega),
        show ((-194:Int)+↑i+194).toNat=i by omega]
    apply noRepeat ⟨t,small⟩ l
    intro i
    have z := Difference.history p t i.val (by omega)
    rw [frame,show (-194:Int)+↑i.val+↑t= -194+↑(i.val+t) by omega,bad _ (by omega)] at z
    exact z.symm
  have r : Bar y 0 (-220-↑t) (-196) := by
    intro i _ hi
    rw [run,a _ (by omega),target,if_pos (by omega)]
    rfl
  have g := (r.grow (by decide) (by omega)).move (by decide) (t-9) (-194) (by omega) (by decide)
  rw [show 0+9+(t-9)=t by omega] at g
  have f := bad 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero,g] at f
  exact Bool.false_ne_true f.symm

theorem Prepared.after (a : Prepared x k w b c d) (h : k≤w.count true+1)
    (l : write k w.length+1<t) : ¬detector.fires (run x t) := by
  let n := t-(write k w.length+1)
  rw [show t=write k w.length+1+n by unfold n;omega,run_add]
  exact Register.after (deliver (a.saved h)) (by unfold n;omega)

theorem Prepared.correct (a : Prepared x k w b c d) (h : k≤w.count true+1) (t : Nat) :
    detector.fires (run x t) ↔ t=write k w.length+1 ∧ answer k w b c d=true := by
  rcases Nat.lt_trichotomy t (write k w.length+1) with l|e|r
  · exact iff_of_false (a.before h (by omega)) (by omega)
  · rw [e,a.result h,and_iff_right rfl]
  exact iff_of_false (a.after h r) (by omega)

end Rule30.HiddenTile.Register
