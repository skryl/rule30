import Rule30.CouplerStripeLaunch
import Rule30.CouplerCompactLimit

/-! The unbounded retreat limit needs a nonperiodic eastern tail.
Any fixed periodic eastern tail imposes a geometric upper bound. -/
namespace Rule30.Coupler.Stripe
open Center.Reverse (word short)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y z : Row} {a b i : Int} {m n t : Nat}

open Wicket.Compact (Same extend literal)

def Dense (a : Int) (m : Nat) (x : Row) :=
  ∀k,∃n,k≤n ∧ Same a m x (launch a n)

theorem longer (h : Dense a m x) : ∃y,Dense a (m+1) y ∧ Same a m x y := by
  have s (u : Bool) : Same a m x (extend x a m u) := by
    intro j l
    rw [extend,if_neg (by omega)]
  have b (y : Row) (u : Bool) (g : Same a m x y) (e : y (a+↑m)=u) :
      Same a (m+1) (extend x a m u) y := by
    intro j l
    by_cases v : j=a+↑m
    · rw [extend,if_pos v,v,e]
    rw [extend,if_neg v,g _ (by omega)]
  by_cases d : Dense a (m+1) (extend x a m false)
  · exact ⟨_,d,s false⟩
  refine ⟨_,?_,s true⟩
  unfold Dense at d
  obtain ⟨j,e⟩ := Classical.not_forall.mp d
  intro k
  obtain ⟨n,u,g⟩ := h (max k j)
  refine ⟨n,by omega,b _ _ g ?_⟩
  cases v : launch a n (a+↑m) with
  | true => rfl
  | false => exact False.elim (e ⟨n,by omega,b _ _ g v⟩)

noncomputable def chain (a : Int) : (m : Nat) → {x : Row // Dense a m x}
  | 0 => ⟨bg a,by
      intro k
      refine ⟨k,by omega,?_⟩
      have f := (through a (t:=0) (n:=k) (by omega)).2.2.1
      simp only [run,Int.natCast_zero,Int.mul_zero,Int.add_zero] at f
      exact fun j l => (f j (by omega)).symm⟩
  | m+1 => ⟨Classical.choose (longer (chain a m).property),
      (Classical.choose_spec (longer (chain a m).property)).1⟩

theorem nested (a : Int) (l : m≤n) : Same a m (chain a m).val (chain a n).val := by
  induction n with
  | zero => rw [show m=0 by omega];intro _ _;rfl
  | succ n ih =>
    by_cases b : m=n+1
    · rw [b];intro _ _;rfl
    intro i e
    rw [ih (by omega) i e,chain]
    exact (Classical.choose_spec (longer (chain a n).property)).2 i (by omega)

noncomputable def infinite (a : Int) : Row := fun j => (chain a (j-a+1).toNat).val j

theorem retreat (a : Int) (t : Nat) : Gate (run (infinite a) t) (bg a) (a+4*↑t) := by
  obtain ⟨n,w,f⟩ := (chain a (5*t+10)).property t
  have c : Same a (5*t+10) (infinite a) (launch a n) := by
    intro i l
    rw [←f i l]
    exact nested a (show (i-a+1).toNat≤5*t+10 by omega) i (by omega)
  have u : Same (a+4*↑t) 10 (run (infinite a) t) (run (launch a n) t) := by
    intro i l
    exact light_cone (fun j _ e => c j (by omega))
  obtain ⟨h,e,v,b⟩ := through a w
  refine ⟨h,e,fun i l => (u i (by omega)).trans (v i l),?_⟩
  rw [literal u (by decide : 10≤10)]
  exact b

theorem bound {p : Int} (l : 0<p) (e : ∀j,b≤j → x j=x (j+p))
    (w : Gate (run x t) (bg a) (a+4*↑t)) : a+3*↑t<b+2*p := by
  have g (s : Nat) (j : Int) (r : b+↑s≤j) : run x s j=run x s (j+p) := by
    induction s generalizing j with
    | zero => exact e j (by omega)
    | succ s ih =>
      rw [run,step,step,ih (j-1) (by omega),ih j (by omega),ih (j+1) (by omega)]
      congr 2 <;> omega
  apply Classical.byContradiction
  intro d
  let i := a+4*↑t-2*p
  obtain ⟨z,n⟩ := w.first
  apply n
  have k := (g t i (by unfold i;omega)).trans (g t (i+p) (by unfold i;omega))
  rw [show i+p+p=a+4*↑t by unfold i;omega,z i (by unfold i;omega)] at k
  rw [←k,bg,bg,decide_eq_decide]
  unfold i;omega

theorem noPeriod (a b : Int) {p : Int} (l : 0<p) :
    ¬∀j,b≤j → infinite a j=infinite a (j+p) := by
  intro e
  have u := bound l e (retreat a (b+2*p-a).toNat)
  omega

end Rule30.Coupler.Stripe
