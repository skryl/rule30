import Rule30.CouplerStripeSelectReturnTurn

/-! During the four extra ticks the same boundary drives the entire unfinished tape in both histories. -/
namespace Rule30.WriteChain.Select.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Switch.Register (right advance Shared)

def dummy (j : Int) : Row := fun k =>
  if k<j then false else (stripe true false).testBit (k-j).toNat

theorem test (j : Int) : Match (dummy j) j (stripe true false) 11 := by
  intro k _
  rw [dummy,if_neg (by omega),show (j+↑k-j).toNat=k by omega]

theorem blank (j : Int) : Shared (j+10) (dummy j) blanks := by
  intro k l
  rw [dummy,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show stripe true false<2^10 by decide) (Nat.pow_le_pow_right (by decide) (show 10≤(k-j).toNat by omega)))

def patch (y : Row) (j : Int) : Row := fun k =>
  if k<j then y k else right (dummy j) 4 k

def before (y : Row) (j : Int) := Code.rewind (patch y j) (j+10) 4

theorem pad (y : Row) (j : Int) : Shared (j+10) (patch y j) blanks := by
  intro k u
  rw [patch,if_neg (by omega),(blank j).after _ _ u,fixed]

theorem rebuilt (y : Row) (j : Int) : right (before y j) 4=patch y j :=
  Code.restore (pad y j) 4

theorem known (y : Row) (j : Int) : Wall (before y j) j := by
  have h : Shared j (before y j) (dummy j) := by
    apply Code.recover (a:=j+10) 4
    · intro k l
      rw [before,Code.still (pad y j) _ _ l,blank j k l]
    intro k l
    rw [rebuilt,patch,if_neg (by omega)]
  intro t e k l
  rw [h.after _ _ (by omega)]
  exact (turn (test j)).quiet t e k l

def Lower (x y : Row) (j : Int) := ∀k,0≤k → k<j → x k=y k

theorem shield {x y : Row} {j : Int} (l : Lower x y j)
    (a : Wall x j) (b : Wall y j) (t : Nat) (e : t≤4) :
    Lower (right x t) (right y t) j := by
  induction t with
  | zero => rwa [Switch.Register.start,Switch.Register.start]
  | succ t ih =>
    have w (k : Int) (u : 0≤k) (v : k<j+2) : right x t k=right y t k := by
      by_cases h : k<j
      · exact ih (by omega) k u h
      rw [show k=j+↑(k-j).toNat by omega,
        a t (by omega) _ (by omega),b t (by omega) _ (by omega)]
    intro k u v
    rw [advance,advance,w k u (by omega),w _ (by omega) (by omega),
      w _ (by omega) (by omega)]

theorem keep {x y : Row} {j : Int} (l : Lower x (before y j) j)
    (a : Wall x j) : Lower (right x 4) y j := by
  intro k u v
  rw [shield l a (known _ _) 4 (by decide) k u v,rebuilt,patch,if_pos v]

end Rule30.WriteChain.Select.Return
