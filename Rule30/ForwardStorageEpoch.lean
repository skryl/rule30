import Rule30.ForwardStorageCausal
import Rule30.ForwardStorageTail
import Rule30.ForwardBank

/-!
Choose an old record and a sweep once. A finite alternative preparation
makes its entire row at the comparison tick exact, with no cutoff on
subsequent observations. The preparation agrees with the ordinary input
on that sweep's whole observed prefix. It also uses the same periodic
background, as proved in ForwardStorageEncoding.
-/
namespace Rule30.Twin.Dual.Storage
open RingScan

def rank (n : Nat) := 2^(width n-1)

def prime (h : Pair) (p : Script) (n : Nat) := stage (seed h p) (rank n)

def alternative (h : Pair) (p : Script) (n i : Nat) (e : Pair) :=
  stage (test h p i e) (rank n-(i+1))

def dateAfter (n m j : Nat) := finish n + stamp m j

theorem doubled (n : Nat) : 2*rank n=finish n := by
  rw [rank,finish,show width n=width n-1+1 by unfold width base;omega,Nat.pow_succ,
    Nat.add_sub_cancel,Nat.mul_comm]

variable (h : Pair) (p : Script) {n i m k j : Nat}

theorem long (a : i≤n) : i+1≤rank n := by
  have t : width n<finish n := Nat.lt_two_pow_self
  rw [← doubled] at t
  unfold width base at t
  omega

theorem distance_time (a : i≤n) : 2*(rank n-(i+1))=stamp n i := by
  rw [date_eq a,date,← show 2*rank n=2^width n from doubled n,Nat.mul_sub]

theorem preparation (n t : Nat) (a : j<width n) :
    atTime (prime h p n) t j=atTime (seed h p) t j := by
  rw [run_eq,run_eq,prime,stage,doubled,finish]
  refine local_steps _ _ (fun k _ _ => ?_)
  have v := Bank.pass_period (seed h p) (width n) 0 k (by omega)
  rw [Nat.zero_add] at v
  exact v

theorem natural (a : i≤n) :
    alternative h p n i (result h p i)=prime h p n := by
  have z := long a
  have d : result h p i=read (stage (seed h p) (i+1)) (base i) := (ordinary h p i).data.symm
  rw [alternative,test,d,unchanged,← sum,show i+1+(rank n-(i+1))=rank n by omega]
  rfl

theorem exact_row (a : i≤n) (e : Pair) :
    atTime (alternative h p n i e) (stamp n i)=test h p i e := by
  rw [run_eq,alternative,stage,distance_time a,cancel]

theorem actual (a : i≤n) :
    atTime (prime h p n) (stamp n i)=stage (seed h p) (i+1) := by
  rw [← natural h p a,exact_row _ _ a,test,
    show result h p i=read (stage (seed h p) (i+1)) (base i) from (ordinary h p i).data.symm,
    unchanged]

theorem substitute (a : i≤n) (e : Pair) :
    atTime (alternative h p n i e) (stamp n i)=
      write (atTime (prime h p n) (stamp n i)) (base i) e := by
  rw [exact_row _ _ a,actual _ _ a];rfl

theorem protected_rays (a : i≤n) (e : Pair) (t : Nat) (b : j<base i+7) :
    atTime (alternative h p n i e) t j=atTime (prime h p n) t j := by
  rw [← natural h p a,run_eq,run_eq]
  refine local_steps _ _ (fun l u _ => ?_)
  apply Loop.prefix_equal (n:=base i+7) _ _ _ (by omega)
  intro r v
  rw [test,test,outside _ _ _ _ (by omega) (by omega),outside _ _ _ _ (by omega) (by omega)]

theorem later_time (a : i≤n) (b : i+k≤m) :
    dateAfter n m (i+k)=stamp n i+date (width m) (2*k) := by
  have v := end_time n
  have t : width m<finish m := Nat.lt_two_pow_self
  have z : 2*(i+k+1)≤width m := by unfold width base;omega
  unfold finish at v t
  rw [dateAfter,date_eq b,date_eq a,finish,date,date,date]
  omega

theorem back_on_clock (n m i : Nat) :
    atTime (prime h p n) (dateAfter n m i)=frame (seed h p) m i := by
  rw [dateAfter,← following,run_eq _ (finish n),prime,stage,doubled,cancel]
  rfl

theorem diagnostic (a : i≤n) (e : Pair) (m r : Nat) :
    atTime (write (atTime (prime h p n) (stamp n i)) (base i) e)
        (dateAfter n m r-stamp n i)=
      atTime (alternative h p n i e) (dateAfter n m r) := by
  have q : stamp n i≤dateAfter n m r := by
    unfold dateAfter stamp
    have t := end_time n
    omega
  rw [← substitute _ _ a,following,Nat.add_sub_of_le q]

theorem unrestricted (a : i≤n) (b : i+k≤m) (e : Pair) (u : j<width m) :
    atTime (alternative h p n i e) (dateAfter n m (i+k)) j=stage (test h p i e) k j := by
  rw [later_time a b,← following,exact_row _ _ a]
  exact observe _ _ _ _ (by unfold width base;omega) u

end Rule30.Twin.Dual.Storage
