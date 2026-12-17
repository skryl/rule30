import Rule30.TrackFlagClusterScale

/-! All epochs e in K ≤ e < 2K occupy one group. Each gets a
separate stride. Their entire combined duration is bounded by
the iterated logarithm at the start of the group. -/
namespace Rule30.TrackPairRead.Cluster
open TrackFlag.Glide (P pos)
open TrackFlag.Walk (edge)
set_option Elab.async false
set_option maxHeartbeats 1800000

def origin (q m e : Nat) :=
  start q m (group e)+stride q (group e)*(e-group e)

variable {q a b k e : Nat}

theorem room (q k : Nat) : stride q k*k≤digits q k := by
  have d : k≤2^(16*k) := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (by decide) (by omega : k≤16*k))
  rw [digits,show 64*k=48*k+16*k by omega,Nat.pow_add,←Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ d

theorem strict (l : a<b) : 2^a<2^b := by
  have y := Nat.pow_le_pow_right (by decide : (2:Nat)>0) l
  rw [Nat.pow_succ] at y
  have := Nat.two_pow_pos a
  omega

theorem stepTower (m : Nat) (l : a<b) : tower m a<tower m b := by
  induction m with
  | zero => exact l
  | succ m ih => exact strict ih

theorem apart (v : 0<q) (m : Nat) (l : a<b) :
    start q m a+digits q a≤start q m b := by
  have y : digits q a<digits q b :=
    Nat.mul_lt_mul_of_pos_left (strict
      (by omega : 64*a<64*b)) v
  have k := stepTower m y
  have h : digits q a<start q m a :=
    Nat.lt_of_le_of_lt (tall m _) (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.le_mul_of_pos_left _ v))
  have u := Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by decide : (2:Nat)>0) k)
  rw [Nat.pow_succ,←Nat.mul_assoc] at u
  unfold start at *
  omega

theorem enclosed (q m e : Nat) :
    origin q m e+stride q (group e)≤start q m (group e)+digits q (group e) := by
  have a := below e
  have h := groupPos e
  have u := Nat.mul_le_mul_left (stride q (group e))
    (show e-group e+1≤group e by omega)
  rw [Nat.mul_succ] at u
  rw [origin,Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.le_trans u (room q _)) _

theorem step (v : 0<q) (m : Nat) (l : 0<e) :
    origin q m e+stride q (group e)≤origin q m (e+1) := by
  have a := floor l
  have b := below e
  by_cases c : e+1<2*group e
  · rw [origin,origin,fixed e _ (by omega : group e≤e+1) c,
      show e+1-group e=e-group e+1 by omega,Nat.mul_succ,Nat.add_assoc]
    exact Nat.le_refl _
  have y : group e<group (e+1) := by
    rw [show e+1=2*group e by omega,double]
    have := groupPos e;omega
  exact Nat.le_trans (enclosed q m e) (Nat.le_trans (apart v m y) (Nat.le_add_right ..))

theorem monotone (v : 0<q) (m : Nat) (l : 0<a) (h : a≤b) :
    origin q m a≤origin q m b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step b h ih =>
    have d := step v m (Nat.lt_of_lt_of_le l h)
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right ..) d)

theorem enough (p : CTS.Program) (e : Nat) :
    edge p (e+1)≤stride (P p) (group e) := by
  have d := below e
  have y := groupPos e
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : (2:Nat)>0)
    (by omega : 16*(e+1+1)≤48*group e))

theorem multiple (p : CTS.Program) (m e : Nat) :
    edge p (e+1) ∣ origin (P p) m e := by
  have a := below e
  have h := groupPos e
  have b : 16*(e+1+1)≤48*group e := by omega
  have d : 48*group e≤digits (P p) (group e) :=
    Nat.le_trans (show 48*group e≤64*group e by omega)
      (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_mul_of_pos_left _ (pos p)))
  have k := Nat.le_trans b (Nat.le_trans d (tall m _))
  exact Nat.dvd_add (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ k))
    (Nat.dvd_mul_right_of_dvd (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ b)) _)

end Rule30.TrackPairRead.Cluster
