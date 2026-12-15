import Rule30.HiddenTileRewind

/-!
A one-shot stationary receiver for a bit initially hidden in the
carrier. Its fixed seven-cell word is tested at every ordinary tick.
-/
namespace Rule30.HiddenTile.Station

variable {x : Row} {n : Nat} {b : Bool}

theorem Calibrated.ones (cal : Calibrated x n) (h : Protected x n)
    (i : Int) (lo : -7≤i) (hi : i<0) : run x (moment n) i=true := by
  have a := cal.arrives h (-i-1).toNat
  rw [show -↑(-i-1).toNat-1=i by omega,target,decide_eq_true (by omega)] at a
  exact a

theorem Calibrated.stripe (cal : Calibrated x n) (h : Protected x n)
    (u : Nat) (i : Int) (hi : i≤ -7) :
    run x (moment n+u) i=decide (i%2=1) := by
  induction u generalizing i with
  | zero =>
    have a := cal.arrives h (-i-1).toNat
    rw [show -↑(-i-1).toNat-1=i by omega,target] at a
    rw [Nat.add_zero,a]
    by_cases e : i%2=1
    · rw [decide_eq_true e,decide_eq_true (by omega)]
    rw [decide_eq_false e,decide_eq_false (by omega)]
  | succ u ih =>
    rw [←Nat.add_assoc,run,step,localRule,ih (i-1) (by omega),ih i hi]
    by_cases g : i%2=1
    · rw [decide_eq_true g,decide_eq_false (show (i-1)%2≠1 by omega),Bool.true_or]
      rfl
    rw [ih (i+1) (by omega),decide_eq_false g,decide_eq_true (show (i-1)%2=1 by omega),
      decide_eq_true (show (i+1)%2=1 by omega)]
    rfl

theorem Calibrated.after (cal : Calibrated x n) (h : Protected x n)
    {t : Nat} (ht : moment n<t) : ¬Alarm x t := by
  let T := moment n
  have pin (u : Nat) : run x (T+u) (-7)=true := cal.stripe h _ _ (by decide)
  have first (i : Int) (l : -6≤i) (r : i≤ -2) : run x (T+1) i=false := by
    rw [run,step,localRule]
    have top (j : Int) (lo : -7≤j) (hi : j<0) : run x T j=true := cal.ones h j lo hi
    rw [top (i-1) (by omega) (by omega),top i (by omega) (by omega),Bool.true_or]
    rfl
  have two : run x (T+2) (-6)=true := by
    change localRule (run x (T+1) (-7)) (run x (T+1) (-6)) (run x (T+1) (-5))=true
    rw [pin,first _ (by decide) (by decide),first _ (by decide) (by decide)]
    rfl
  have mid (i : Int) (l : -5≤i) (r : i≤ -4) : run x (T+2) i=false := by
    change localRule (run x (T+1) (i-1)) (run x (T+1) i) (run x (T+1) (i+1))=false
    rw [first _ (by omega) (by omega),first _ (by omega) (by omega),first _ (by omega) (by omega)]
    rfl
  have stable (k : Nat) :
      run x (T+(3+k)) (-6)=false ∧ run x (T+(3+k)) (-5)=true := by
    induction k with
    | zero =>
      change localRule (run x (T+2) (-7)) (run x (T+2) (-6)) (run x (T+2) (-5))=false ∧
        localRule (run x (T+2) (-6)) (run x (T+2) (-5)) (run x (T+2) (-4))=true
      rw [pin,two,mid _ (by decide) (by decide),mid _ (by decide) (by decide)]
      exact ⟨rfl,rfl⟩
    | succ k ih =>
      let u := 3+k
      change localRule (run x (T+u) (-7)) (run x (T+u) (-6)) (run x (T+u) (-5))=false ∧
        localRule (run x (T+u) (-6)) (run x (T+u) (-5)) (run x (T+u) (-4))=true
      rw [pin,show run x (T+u) (-6)=false from ih.1,show run x (T+u) (-5)=true from ih.2]
      simp [localRule]
  intro bad
  have later : T<t := ht
  by_cases e : t=T+1
  · rw [e] at bad
    exact Bool.false_ne_true ((first (-6) (by decide) (by decide)).symm.trans
      (bad _ (by decide) (by decide)))
  by_cases f : t=T+2
  · rw [f] at bad
    exact Bool.false_ne_true ((mid (-5) (by decide) (by decide)).symm.trans
      (bad _ (by decide) (by decide)))
  have z := (stable (t-(T+3))).1
  rw [show T+(3+(t-(T+3)))=t by omega] at z
  exact Bool.false_ne_true (z.symm.trans (bad _ (by decide) (by decide)))

theorem exact (cal : Calibrated x n) (h : Upper x n b) (t : Nat) :
    Alarm x t ↔ t=moment n ∧ b=true := by
  constructor
  · intro bad
    have w : t=moment n := by
      have z := cal.ones h.protected (-3) (by decide) (by decide)
      have e : ¬t<moment n := fun l => h.before z l bad
      have f : ¬moment n<t := fun l => cal.after h.protected l bad
      omega
    rw [w] at bad
    exact ⟨w,h.report.symm.trans (bad _ (by decide) (by decide))⟩
  · rintro ⟨rfl,rfl⟩ i lo hi
    by_cases z : i=0
    · rw [z];exact h.report
    exact cal.ones h.protected i (by omega) (by omega)

end Rule30.HiddenTile.Station
