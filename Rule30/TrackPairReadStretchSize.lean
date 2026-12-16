import Rule30.TrackPairReadBudget

/-! A bit-length change of the shorter schedule. The new time itself
has room for every packed index. The width depends only on the
original strobe, including in gaps between labels. -/
namespace Rule30.TrackPairRead.Stretch
open Rotor.Front.Pair.Compass
open Queue (panel Panel)
open Serial (scale)
open Wide (budget pitch guard)
set_option Elab.async false
set_option maxHeartbeats 2000000

def sizeAt (q : Panel) (u : Nat) :=
  let x := (u/(144*scale q)).log2
  x/4-x/8

def bits (p : CTS.Program) (u : Nat) := u.log2+4+budget p (sizeAt (panel p) u)
def time (p : CTS.Program) (u : Nat) := 3*2^(bits p u)+u

theorem budgetUp (p : CTS.Program) {m n : Nat} (h : m≤n) : budget p m≤budget p n := by
  have a : guard p m≤guard p n := Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ h))) _
  have b : pitch p m≤pitch p n := Nat.mul_le_mul (Nat.succ_le_succ a) h
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ b) (Nat.succ_le_succ h))

theorem smaller {d x : Nat} : (x/2^d).log2≤x.log2-d := by
  by_cases h : x/2^d=0
  · rw [h,Nat.log2_zero];omega
  have z : x≠0 := by intro a;subst x;simp at h
  have t := Nat.log2_self_le h
  have v := Nat.le_trans (Nat.mul_le_mul_right (2^d) t) (Nat.div_mul_le_self ..)
  rw [←Nat.pow_add] at v
  have := (Nat.le_log2 z).mpr v
  omega

theorem bound (q : Panel) (u : Nat) :
    Short.count q (Short.epoch q u)≤sizeAt q u := by
  let g := Short.guess q u
  have e : Short.epoch q u/scale q=u/(144*scale q)/2^(4*g) := by
    rw [Short.epoch,Short.pad,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
    rw [show 144=9*16 from rfl]
    dsimp only [g]
    congr 1
    ac_rfl
  rw [Short.count,e]
  have a := smaller (x:=u/(144*scale q)) (d:=4*g)
  dsimp only [sizeAt,g,Short.guess] at *
  omega

theorem sizeUp (q : Panel) {u v : Nat} (h : u≤v) : sizeAt q u≤sizeAt q v := by
  have p : 0<144*scale q := by unfold scale;omega
  have d := Short.ascending ((Nat.le_div_iff_mul_le p).mpr (Nat.le_trans
    (Nat.div_mul_le_self u _) h))
  dsimp only [sizeAt]
  omega

theorem widthUp (p : CTS.Program) {u v : Nat} (h : u≤v) : bits p u≤bits p v :=
  Nat.add_le_add (Nat.add_le_add_right (Short.ascending h) _) (budgetUp p (sizeUp _ h))

theorem strict (p : CTS.Program) {u v : Nat} (h : u<v) : time p u<time p v :=
  Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (widthUp p (Nat.le_of_lt h)))) h

theorem order (p : CTS.Program) (u v : Nat) : time p u<time p v ↔ u<v := by
  constructor
  · intro t
    by_cases h : v<u
    · have := strict p h;omega
    by_cases e : u=v
    · subst v;omega
    omega
  exact strict p

theorem after (p : CTS.Program) (u : Nat) : u≤time p u := Nat.le_add_left ..
theorem residue (p : CTS.Program) (u : Nat) : time p u%3=u%3 := by simp [time,Nat.add_mod]

theorem inside (p : CTS.Program) (u : Nat) : u<2^(bits p u) :=
  Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by unfold bits;omega))

theorem length (p : CTS.Program) (u : Nat) : (time p u).log2=bits p u+1 := by
  have a := inside p u
  have n : time p u≠0 := by unfold time;omega
  have b : bits p u+1≤(time p u).log2 := by
    rw [Nat.le_log2 n,Nat.pow_succ,time];omega
  have c : (time p u).log2<bits p u+1+1 := by
    rw [Nat.log2_lt n,Nat.pow_succ,Nat.pow_succ,time];omega
  omega

theorem space (p : CTS.Program) (u k : Nat) :
    let n := Short.count (panel p) (Short.epoch (panel p) u)-k
    u.log2+5+budget p n≤(time p u).log2 := by
  have g := budgetUp p (Nat.le_trans
    (Nat.sub_le (Short.count (panel p) (Short.epoch (panel p) u)) k) (bound _ _))
  rw [length,bits]
  dsimp only
  omega

end Rule30.TrackPairRead.Stretch
