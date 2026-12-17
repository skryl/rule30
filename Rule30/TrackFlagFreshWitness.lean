import Rule30.TrackFlagFreshStream

/-! Every finite input receives arbitrarily late blocks with ten
ones in the first packet of row two. These proposals deliberately
have invalid octal digits. They synchronize the receiver even on
a divergent computation. -/
namespace Rule30.TrackPairRead.Fresh
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (body)
open TrackFlag.Slate
set_option Elab.async false
set_option maxHeartbeats 1900000

variable {n q a : Nat} {w : Word}

theorem large (d : 3≤n) : n+1<n*n := by
  have f := Nat.mul_le_mul_right n d
  omega

theorem calibration (h : w.length≤n) (d : 3≤n) :
    ∃x,x<radix n^n ∧ x%radix n=body w ∧ packet n x n=1023 := by
  let r := radix n
  let u := 63+r*7
  let x := body w+r*u
  have b : 512≤r := Nat.pow_le_pow_right (by decide : (8:Nat)>0) d
  have l : body w<r := TrackFlag.Slate.fits.mpr h
  have k : u<r^2 := by
    have v := Nat.mul_le_mul_left r (show 8≤r by omega)
    rw [Nat.pow_two]
    unfold u;omega
  have p : x<r^3 := by
    have v := Nat.mul_le_mul_left r k
    rw [Nat.mul_succ] at v
    rw [show (3:Nat)=2+1 by rfl,Nat.pow_succ']
    unfold x;omega
  have y : x/r=u := by
    rw [show x=body w+r*u by rfl,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt l,Nat.zero_add]
  have i : u%r=63 := by rw [show u=63+r*7 by rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have j : u/r%r=7 := by
    rw [show u=63+r*7 by rfl,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),
      Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
  refine ⟨x,Nat.lt_of_lt_of_le p (Nat.pow_le_pow_right (by omega : r>0) d),?_,?_⟩
  · exact (Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt l)
  have t := large d
  have v : flags n n=1 := by simp [flags,show n≠0 by omega,show n+1≠n*n by omega]
  change x/radix n=u at y
  change u%radix n=63 at i
  change u/radix n%radix n=7 at j
  simp only [packet,header,upper,lower,Nat.div_self (by omega : 0<n),Nat.pow_one,
    Nat.mod_self,Nat.pow_zero,Nat.div_one,y,i,j,v]

theorem offered (q : Nat) (w : Word) (cut : Nat) :
    ∃a,cut<a ∧ block q a ∧ ask a=body w ∧ 3≤side a ∧
      packet (side a) (ticket a) (side a)=1023 := by
  obtain ⟨b,l,t,h,u⟩ := tall q cut (w.length+3)
  obtain ⟨x,v,i,j⟩ := calibration (w:=w) (n:=side b) (by omega) (by omega)
  obtain ⟨a,f,g,k,m⟩ := place t h v
  exact ⟨a,by omega,g,by rwa [ask,m,k],by omega,by rwa [m,k]⟩

theorem ten (j : Nat) (l : j<10) : pull 1023 (6+j)=true := by
  have a : ∀i : Fin 10,pull 1023 (6+i.val)=true := by decide +kernel
  exact a ⟨j,l⟩

end Rule30.TrackPairRead.Fresh
