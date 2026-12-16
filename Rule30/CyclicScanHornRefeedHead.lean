import Rule30.CyclicScanHornRefeedSound

/-! Every physical four-cell group and occupancy marker on the edited trajectory. The earlier and later interventions take effect only after their own contact times. -/
namespace Rule30.CyclicScan.Horn.Refeed
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

def choice (p q : Nat) (a u v : Bool) (j : Nat) :=
  if j≤2 then a else if j≤second p q then u else v

variable {x y : Row} {p q j : Nat} {a : Bool} {i : Phase}

theorem branch (g : Ready x p q a true) (u v : Bool) (j : Nat) :
    Aligned (path x p q u v (tick j)) (feed p q) (4*j)
      (label p q (choice p q a u v j) true j) := by
  have h := interval p q
  rw [path,choice]
  by_cases l : j≤2
  · rw [if_pos l,if_pos (show tick j<quarter 2 by unfold quarter tick period;omega)]
    exact g.here _
  rw [if_neg l,if_neg (show ¬tick j<quarter 2 by unfold quarter tick period;omega)]
  by_cases r : j≤second p q
  · rw [if_pos r,if_pos (show tick j<quarter (second p q) by unfold quarter tick period;omega)]
    exact (firstReady g u).future (Nat.le_refl _) (by omega) (by omega)
  rw [if_neg r,if_neg (show ¬tick j<quarter (second p q) by unfold quarter tick period;omega)]
  exact (secondReady g u v).future (by omega) h.2.1 (by omega)

theorem identical (g : Aligned x (feed p q) (4*j) i) (h : Aligned y (feed p q) (4*j) i) :
    rawHead x p q j=rawHead y p q j := by
  have w (r : Int) (l : r≤7) : x r=y r := by
    by_cases z : r<0
    · exact (g.base _ z).trans (h.base _ z).symm
    have k : 8≤width i := (by decide : ∀v,8≤width v) _
    have e := (g.word r.toNat (by omega)).symm.trans (h.word r.toNat (by omega))
    rwa [show (0:Int)+↑r.toNat=r by omega] at e
  simp only [rawHead,dWord,hWord,w (-7) (by decide),w (-6) (by decide),w (-5) (by decide),
    w (-4) (by decide),w (-3) (by decide),w 0 (by decide),w 3 (by decide),
    w 4 (by decide),w 5 (by decide),w 7 (by decide)]

theorem word (g : Ready x p q a true) (u v : Bool) (j : Nat) :
    rawHead (path x p q u v (tick j)) p q j=bits (head (line p q (choice p q a u v j) true j)) := by
  have h := ready p q (choice p q a u v j) true
  rw [identical (branch g u v j) (h.here j)]
  exact h.word _

theorem occupied (g : Ready x p q a true) (u v : Bool) (j : Nat) :
    path x p q u v (tick j+1438) sensor=true ↔ line p q (choice p q a u v j) true j≠[] := by
  have h := ready p q v true
  rw [(trace g h u _).1,←Bool.not_eq_false,h.high,Ne,ended,ended]
  by_cases z : second p q<j
  · rw [choice,if_neg (by have := interval p q;omega),if_neg (by omega)]
  have d : ¬boundary p q true≤j := by rw [show boundary p q true=late p q by rfl];have := interval p q;omega
  simp [d]

end Rule30.CyclicScan.Horn.Refeed
