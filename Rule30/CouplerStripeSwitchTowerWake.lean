import Rule30.CouplerStripeSwitchTowerCross

/-! At an identical fixed moving address, compare the activated
row with any seven-tick return there. The old targets repeatedly
agree yet their next written bits differ. -/
namespace Rule30.WriteChain.Switch.Tower
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Clock (Returns)
open Quartet (target reg setupTime Split Retains Responds Varies Cycle)
open Quartet.Signal (recurring)

variable {x y : Row} {i j : Int} {s t u m : Nat}

theorem quiet (j : Int) : Returns background j 0 7 := by
  intro i _
  rw [evolves,evolves,Switch.later]

theorem repeats (q : Returns y j t 7) (r : i+8≤j) (m : Nat) :
    Cycle (reg y i 0) t (span m) := by
  intro k l
  have w := (q.later l).times (2^m) _ r
  simpa only [reg,target,Nat.zero_add,span] using w

theorem varies (h : Live x i) (p : 0<m) (q : Returns y j t 7) (r : pos x i m+8≤j) :
    Varies (reg x (pos x i m) 0) (reg y (pos x i m) 0) := by
  intro u v flat
  have z : 2*span m ∣ span m := by
    apply h.exact p _ (t+u) false
    intro k l
    have a := flat (k+span m) (by omega)
    rw [repeats q r m _ (by omega)] at a
    have b := flat k (by omega)
    have e := (show ∀a b c : Bool,(a ^^ c)=(b ^^ c) → (a ^^ b)=false by decide)
      _ _ _ (a.trans b.symm)
    simpa only [reg,Nat.zero_add] using e
  have a := Nat.le_of_dvd (positive m) z
  have b := positive m
  omega

theorem fixed (h : Live x i) (p : 0<m) (q : Returns y j t 7) (r : pos x i m+8≤j)
    (a : settles x i m≤u) (b : t≤u) :
    Responds (reg x (pos x i m) 0) (reg y (pos x i m) 0) u (2*span m) := by
  have f := repeats q r m
  refine (varies h p q r).responds (recurring (h.engine p) (by rw [Nat.zero_add];exact a))
    ?_ (Nat.mul_pos (by decide) (positive _))
  intro k g
  rw [Nat.two_mul,←Nat.add_assoc,f _ (by omega),f _ (by omega)]

def Writes (x y : Row) (i : Int) (u L : Nat) :=
  ∃t,u≤t ∧ t<u+L ∧ Split x y i i t t ∧
    (Retains x i (t+1) ↔ ¬Retains y i (t+1))

theorem awake (h : Live x i) (p : 0<m) (a : settles x i m≤u) :
    Writes x background (pos x i m) u (2*span m) := by
  have e := changes (fixed h p (quiet (pos x i m+8)) (Int.le_refl _) a (Nat.zero_le _))
  simpa only [Changes,Writes,Nat.zero_add] using e

end Rule30.WriteChain.Switch.Tower
